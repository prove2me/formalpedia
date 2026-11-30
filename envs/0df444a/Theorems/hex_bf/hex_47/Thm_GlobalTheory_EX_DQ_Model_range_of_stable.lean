-- Prove2me | Theorems.hex_bf.hex_47.Thm_GlobalTheory_EX_DQ_Model_range_of_stable
-- name    : GlobalTheory.EX.DQ.Model.range_of_stable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:56:32.294456+00:00
-- url     : https://prove2.me/theorems/bf4763aa-d75f-5490-8355-d3d2ded2576e
-- title:
--   Model: range of stable
-- statement:
--   The Model construction uses the range of stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/NotMtStableOfFree.lean#L122-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/NotMtStableOfFree.lean#L122-L133

import Mathlib
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_f3.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotMtStableOfFree
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.DQ GlobalTheory.EX.DQ.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB NumberField
variable {O L V : Type} [CommRing O] [Field L] [NumberField L] [AddCommGroup V] [Module ℂ V] {φ : O →+* ℂ}

theorem GlobalTheory.EX.DQ.Model.range_of_stable (σ : L →+* ℂ) (M : Rows.OLat O φ V) (hli : LinearIndependent ℂ (fun v : M.gen => (v : V)))
    {v : V} (hv : v ∈ M.gen) (a : 𝓞 L) (h : ∀ y ∈ M.carrier, σ (a : L) • y ∈ M.carrier) : σ (a : L) ∈ Set.range φ := by sorry
