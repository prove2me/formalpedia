-- Prove2me | Theorems.hex_65.hex_a5.Thm_GlobalTheory_FormalDegree_Model_isDS_detPow_perm
-- name    : GlobalTheory.FormalDegree.Model.isDS_detPow_perm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:31:26.876128+00:00
-- url     : https://prove2.me/theorems/65a559a6-5482-572c-919c-23f5a4ec9271
-- title:
--   Model: is DS det Pow perm
-- statement:
--   The Model construction uses the is DS det Pow perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/DiscreteSeriesUnitary₂/UnitaryOneOneChambers.lean#L236-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/DiscreteSeriesUnitary₂/UnitaryOneOneChambers.lean#L236-L242

import Mathlib
import Definitions.hex_f4.hex_49.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__SubmatrixMemUJsetIff_2a19d0d76c348cec
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_c7.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__UnitaryOneOneChambers_bcbffca318838353
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.FormalDegree GlobalTheory.FormalDegree.Model

theorem GlobalTheory.FormalDegree.Model.isDS_detPow_perm (n : ℕ) (s : Bool) (m : ℤ) (π : Equiv.Perm (Fin n)) :
    IsDS ((fun _ : Fin n => s) ∘ π) (lamDet n m) (fun g => detPow n m (g.submatrix π.symm π.symm)) := by sorry
