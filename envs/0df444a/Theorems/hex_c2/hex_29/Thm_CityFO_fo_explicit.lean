-- Prove2me | Theorems.hex_c2.hex_29.Thm_CityFO_fo_explicit
-- name    : CityFO.fo_explicit
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:16:02.347343+00:00
-- url     : https://prove2.me/theorems/c229e42c-b576-5d87-89cd-28e4900e12de
-- title:
--   FO^⊥: OW-CPA implies IND-CCA
-- statement:
--   Let $E$ be an $s$-spread PKE with $s\ge0$ and correctness error $\delta$. For every IND-CCA adversary $B$ against the KEM $\mathsf{FO}^{\perp}[E]=\mathsf U^{\perp}[\mathsf T[E,G],H]$ making at most $q_G$, $q_H$, $q_D$ queries to $G$, $H$ and decapsulation, $$\mathrm{Adv}^{\mathrm{ind\text{-}cca}}(B)\le(q_G+q_H+2)\delta+q_D s+(q_G+q_H+1)\,\mathrm{Adv}^{\mathrm{ow\text{-}cpa}}_E(\mathsf{foRed}(B)),$$ with $\mathsf{foRed}=\mathsf{redT}\circ\mathsf{redU}_{\mathrm{true}}$.
-- source:
--   D. Hofheinz, K. Hövelmanns, E. Kiltz, A modular analysis of the Fujisaki–Okamoto transformation, TCC 2017, https://eprint.iacr.org/2017/604 (§3.3, FO^⊥ = U^⊥ ∘ T; constants our own conservative accounting)

import Mathlib
import Definitions.hex_be.hex_b4.Def_CityFO

namespace CityFO

/-- **FO^⊥ = U^⊥ ∘ T: OW-CPA ⇒ IND-CCA (HHK17, §3.3).** For every `s`-spread scheme `E`
with correctness error `δ` and every IND-CCA adversary against the KEM `U^⊥[T[E, G], H]`
making at most `q_G`, `q_H`, `q_D` queries to `G`, `H` and decapsulation,
`Adv^{ind-cca}(B) ≤ (q_G + q_H + 2)·δ + q_D·s + (q_G + q_H + 1)·Adv^{ow-cpa}_E(foRed B)`. -/
theorem fo_explicit {KC RC PK SK M CT K : Type} [Fintype KC] [Fintype RC] [Nonempty RC]
    [Fintype M] [DecidableEq M] [Nonempty M] [Fintype CT] [DecidableEq CT] [Fintype K]
    [Nonempty K] (E : PKE KC RC PK SK M CT) (s : ℝ) (hs0 : 0 ≤ s) (hs : E.Spread s) (qG qH qD : ℕ)
    (B : OAdv (PK × CT × K) (KQ M (M × CT) CT) (KR RC K) Bool)
    (hG : B.Bounded kIsG qG) (hH : B.Bounded kIsH qH) (hD : B.Bounded kIsD qD) :
    advCCA (Uperp (TF E)) B ≤
      (qG + qH + 2 : ℝ) * corrErr E + qD * s +
        (qG + qH + 1 : ℝ) * advOWCPA E (foRed E true (qG + qH) B) := by sorry
end CityFO
