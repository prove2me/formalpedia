-- Prove2me | Theorems.hex_ca.hex_87.Thm_CryptologyCity_general_forking_lemma
-- name    : CryptologyCity.general_forking_lemma
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T23:22:44.149721+00:00
-- url     : https://prove2.me/theorems/ca870db9-aa56-5fdb-a009-d60126783983
-- title:
--   General forking lemma: $\mathrm{frk} \ge \mathrm{acc}\,(\mathrm{acc}/q - 1/|C|)$
-- statement:
--   Let $\Omega$ be a type with a distribution $\nu$, let $H$ be a finite type with decidable equality, let $C \subseteq H$ be nonempty, let $q \in \mathbb N$ and let $J : \Omega \times H^q \to \{\bot\} \cup \{0, \ldots, q - 1\}$. Draw $\omega \leftarrow \nu$ and $h, h' \leftarrow C^q$ independently and uniformly. Let $\mathrm{acc} = \Pr[J(\omega, h) \ne \bot]$, and let $\mathrm{frk}$ be the probability that $J(\omega, h) = i \ne \bot$, $J(\omega, \tilde h) = i$ for $\tilde h_j = h_j$ ($j < i$) and $\tilde h_j = h'_j$ ($j \ge i$), and $h_i \ne h'_i$. Then
--   $$\mathrm{acc}\left(\frac{\mathrm{acc}}{q} - \frac{1}{|C|}\right) \le \mathrm{frk}.$$
-- source:
--   Cryptology City, Forking lemma, https://cryptology.city/Folklore/forking-lemma (frk ≥ acc·(acc/q − 1/h)). Bellare–Neven, ACM CCS 2006, Lemma 1, https://doi.org/10.1145/1180405.1180453.

import Definitions.hex_4e.hex_fe.Def_CryptologyCity_SchnorrROM
open scoped ENNReal

namespace CryptologyCity

theorem general_forking_lemma {Ω H : Type*} [Fintype H] [DecidableEq H] (ν : PMF Ω)
    (C : Finset H) (hC : C.Nonempty) (q : ℕ) (J : Ω → (Fin q → H) → Option (Fin q)) :
    ((ν.bind fun ω => (iidPMF (PMF.uniformOfFinset C hC) q).map fun h => (J ω h).isSome)
        true).toReal *
      (((ν.bind fun ω => (iidPMF (PMF.uniformOfFinset C hC) q).map fun h => (J ω h).isSome)
        true).toReal / q - 1 / C.card) ≤
    ((ν.bind fun ω => (iidPMF (PMF.uniformOfFinset C hC) q).bind fun h =>
        (iidPMF (PMF.uniformOfFinset C hC) q).map fun h' =>
          match J ω h with
          | none => false
          | some i => decide (J ω (fun j => if j < i then h j else h' j) = some i ∧ h i ≠ h' i))
        true).toReal := by sorry

end CryptologyCity
