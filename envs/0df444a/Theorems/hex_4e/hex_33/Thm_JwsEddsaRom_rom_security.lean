-- Prove2me | Theorems.hex_4e.hex_33.Thm_JwsEddsaRom_rom_security
-- name    : JwsEddsaRom.rom_security
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T08:30:40.104884+00:00
-- url     : https://prove2.me/theorems/4e33e0d7-8ff6-5f3b-963b-b58e9bddae33
-- title:
--   Point-level EdDSA is EUF-CMA secure in the ROM under DLOG (forking bound)
-- statement:
--   **EdDSA (point level) is existentially unforgeable in the random-oracle model under the discrete-logarithm assumption, by the forking reduction.** Let $A$ be an additive abelian group, $B\in A$, and let $L$ be a prime such that $B$ generates all of $A$ and has order $L$ (so $A\cong\mathbb Z/L$ is the prime-order group). Let $M$ be a message type with decidable equality and $C\subseteq\mathbb Z/L$ nonempty. Let $\mathcal F$ be a forger all of whose programs make at most $q_H$ hash queries and at most $q_S$ signing queries on every branch. Let $\varepsilon=\mathrm{Adv}^{\mathrm{euf\text{-}cma}}_{\mathcal F}$ be its winning probability in the point-level EdDSA game of `JwsEddsaRom`, let $\delta=q_S(q_H+q_S)/L$, and let $\mathcal B$ be the forking reduction `schnorrFork` built from $\mathcal F$. Then
--   $$\frac{\left(\max(\varepsilon-\delta,0)\right)^2}{q_H+1}-\frac1{|C|}\ \le\ \mathrm{Adv}^{\mathrm{dl}}_{\mathcal B},$$
--   where $\mathrm{Adv}^{\mathrm{dl}}_{\mathcal B}$ is the probability that $\mathcal B$ outputs the discrete logarithm of a uniformly random point $[x]B$.
--
--   **Reading.** If the discrete logarithm is hard for $\mathcal B$, then $\varepsilon$ is at most $\delta$ plus a quantity of the order of the square root of $(q_H+1)\,\mathrm{Adv}^{\mathrm{dl}}_{\mathcal B}+(q_H+1)/|C|$. The proof reduces to the already published theorem `CryptologyCity.schnorr_rom_security`: the verification test of the game is shown to coincide with the Schnorr one.
--
--   **Limits.** This is a security proof in an idealised model, not an attack and not a statement about any implementation. It does not cover: the full Ed25519 or Ed448 curve group (cofactors 8 and 4; the hypothesis makes $B$ generate all of $A$), the deterministic nonce of RFC 8032 (the nonce is uniform here), octet encodings or non-canonical encodings, the cofactored verification equation, the concrete SHA-512 or SHAKE256 hash, low-$s$ or strong unforgeability (a forgery on an already signed message does not win), multi-user or key-substitution settings, or side channels.
-- source:
--   Bellare and Neven, 'Multi-signatures in the plain public-key model and a general forking lemma' (CCS 2006) and Pointcheval and Stern, 'Security arguments for digital signatures and blind signatures' (J. Cryptology 2000) for the forking reduction of Schnorr signatures; Cryptology City, https://cryptology.city/Reductions/dlog-and-rom-to-schnorr-signatures-sch91 (published theorem CryptologyCity.schnorr_rom_security, id a2116c31-7349-5f74-89c9-f88fabe7590a); EdDSA verification equation: RFC 8032 section 5.2.7, https://www.rfc-editor.org/rfc/rfc8032.html. Not a claim from RFC 8032, which contains no security proof.

import Definitions.hex_76.hex_03.Def_JwsEddsaRom

open scoped ENNReal
open CryptologyCity

namespace JwsEddsaRom

theorem rom_security {A : Type} [AddCommGroup A] [DecidableEq A] {M : Type*} [DecidableEq M]
    (B : A) (L : ℕ) [Fact L.Prime] (hg : IsCyclicGroupOfOrder (Multiplicative.ofAdd B) L)
    (C : Finset (ZMod L)) (hC : C.Nonempty) (qH qS : ℕ)
    (F : SchnorrForger (Multiplicative A) M L)
    (hF : ∀ X, ∀ P ∈ (F X).support, P.Within qH qS) :
    ((eddsaEUFAdv B L C hC F - (qS * (qH + qS) : ℝ≥0∞) / L).toReal) ^ 2 / (qH + 1) -
        1 / C.card ≤
      (dlogAdv (Multiplicative.ofAdd B) L
        (schnorrFork (Multiplicative.ofAdd B) L C hC qH qS F)).toReal := by sorry

end JwsEddsaRom
