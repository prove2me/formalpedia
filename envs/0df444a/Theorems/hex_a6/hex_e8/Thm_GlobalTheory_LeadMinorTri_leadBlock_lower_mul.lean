-- Prove2me | Theorems.hex_a6.hex_e8.Thm_GlobalTheory_LeadMinorTri_leadBlock_lower_mul
-- name    : GlobalTheory.LeadMinorTri.leadBlock_lower_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:28:14.354914+00:00
-- url     : https://prove2.me/theorems/a6e865ba-9f9e-5b43-a4c1-cfa844b1ec5b
-- title:
--   Lead Minor Tri: lead Block lower mul
-- statement:
--   The Lead Minor Tri construction uses the lead Block lower mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumFinEqSumCastLEOfVanish.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumFinEqSumCastLEOfVanish.lean#L17-L25

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_3e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumFinEqSumCastLEOfVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.LeadMinorTri

theorem GlobalTheory.LeadMinorTri.leadBlock_lower_mul {n l : ℕ} (hl : l ≤ n) (c z : Matrix (Fin n) (Fin n) ℂ)
    (hc : ∀ i j, i < j → c i j = 0) :
    (c * z).submatrix (Fin.castLE hl) (Fin.castLE hl) =
      c.submatrix (Fin.castLE hl) (Fin.castLE hl) * z.submatrix (Fin.castLE hl) (Fin.castLE hl) := by sorry
