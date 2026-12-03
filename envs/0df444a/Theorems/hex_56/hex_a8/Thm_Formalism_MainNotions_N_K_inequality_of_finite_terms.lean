-- Prove2me | Theorems.hex_56.hex_a8.Thm_Formalism_MainNotions_N_K_inequality_of_finite_terms
-- name    : Formalism.MainNotions.N.K.inequality_of_finite_terms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:38:06.418931+00:00
-- url     : https://prove2.me/theorems/56a880f9-41cf-5350-bed2-8ced8fca4b8c
-- title:
--   K: inequality of finite terms
-- statement:
--   The K construction uses the inequality of finite terms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/HigherColumnInvariantsBound.lean#L35-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/HigherColumnInvariantsBound.lean#L35-L103

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N

theorem Formalism.MainNotions.N.K.inequality_of_finite_terms (e : ℕ) (he : e ≠ 0) (eO : ℕ∞) (heO : eO = e) (lhs : ℕ∞) (what₂ cols qs : Finset ℕ)
    (rowLen h0d z : ℕ → ℕ∞) (e' j deg : ℕ → ℕ) (vδ s H0 : ℕ∞) (Sha : ℕ → ℕ∞) (hE t cB Nn : ℕ)
    (hR : ∀ w ∈ what₂, rowLen w ≠ ⊤) (hH : ∀ w ∈ cols, h0d w ≠ ⊤) (hv : vδ ≠ ⊤) (hs : s ≠ ⊤)
    (hSha : ∀ k ∈ Finset.Ioo 0 t, Sha k ≠ ⊤) (hH0 : H0 ≠ ⊤) (hz : ∀ w ∈ qs, z w ≠ ⊤)
    (hd : lhs ≤
      ∑ w ∈ what₂, rowLen w +
        ∑ w ∈ cols, (eO * (e' w : ℕ∞) + (j w : ℕ∞) * (eO * (e' w : ℕ∞) + vδ) + 2 * vδ + h0d w) + s +
        ∑ k ∈ Finset.Ioo 0 t, Sha k + eO * (hE : ℕ∞) +
        (t : ℕ∞) * eO * (cB : ℕ∞) * ∑ w ∈ what₂, ((deg w : ℕ∞) + 2) +
        4 * ((Nn : ℕ∞) + t) * ((cols.card : ℕ∞) + 1) * vδ +
        (t : ℕ∞) * (cols.card : ℕ∞) * H0 + (t : ℕ∞) * ∑ w ∈ qs, z w) :
    qU e lhs ≤
      ∑ w ∈ what₂, qU e (rowLen w) +
        ∑ w ∈ cols, ((e' w : ℚ) + (j w : ℚ) * ((e' w : ℚ) + qU e vδ) + 2 * qU e vδ + qU e (h0d w)) +
        qU e s + ∑ k ∈ Finset.Ioo 0 t, qU e (Sha k) + (hE : ℚ) +
        (t : ℚ) * (∑ w ∈ what₂, ((deg w : ℚ) + 2) * (cB : ℚ)) +
        4 * ((Nn : ℚ) + t) * ((cols.card : ℚ) + 1) * qU e vδ +
        (t : ℚ) * (cols.card : ℚ) * qU e H0 + (t : ℚ) * ∑ w ∈ qs, qU e (z w) := by sorry
