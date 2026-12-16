-- Prove2me | Theorems.hex_6a.hex_d5.Thm_GlobalTheory_LocM_StepFrame_basis_iff_det
-- name    : GlobalTheory.LocM.StepFrame.basis_iff_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:01:15.888248+00:00
-- url     : https://prove2.me/theorems/6ad59efc-0d01-5516-9981-6726a8af4a9e
-- title:
--   Step Frame: basis iff det
-- statement:
--   The Step Frame construction uses the basis iff det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasDROfAllStepsHold.lean#L24-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasDROfAllStepsHold.lean#L24-L35

import Mathlib
import Definitions.hex_15.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EpsZeroCompOfIsTanAtG
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCommonModOfIsDiag
import Definitions.hex_b0.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepHoldsLocalTangentFramesStatement
import Definitions.hex_48.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDROfAllStepsHold
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open GlobalTheory.LocM.MapComp GlobalTheory.LieLocBasis GlobalTheory.ShFam.EigLoc
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.StepFrame

theorem GlobalTheory.LocM.StepFrame.basis_iff_det {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] {n : ℕ} {b V : Fin n → N}
    (hb : LinearIndependent R b ∧ Submodule.span R (Set.range b) = ⊤) (A : Fin n → Fin n → R)
    (hA : ∀ i, V i = ∑ j, A i j • b j) :
    (LinearIndependent R V ∧ Submodule.span R (Set.range V) = ⊤) ↔ IsUnit (Matrix.of A).det := by sorry
