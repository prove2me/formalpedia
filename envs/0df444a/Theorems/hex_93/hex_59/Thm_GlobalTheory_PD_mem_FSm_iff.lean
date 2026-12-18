-- Prove2me | Theorems.hex_93.hex_59.Thm_GlobalTheory_PD_mem_FSm_iff
-- name    : GlobalTheory.PD.mem_FSm_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:07:31.417788+00:00
-- url     : https://prove2.me/theorems/93590a91-d395-5bf8-a711-2846120388e2
-- title:
--   PD: mem FSm iff
-- statement:
--   The PD construction uses the mem FSm iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAffCoverSpec.lean#L169-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAffCoverSpec.lean#L169-L175

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_04.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormOneAddMulSmul
import Definitions.hex_5d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelDbarAdditiveComplexLinearOne
import Definitions.hex_93.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormDelDbarSmooth
import Definitions.hex_bf.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DetJacMatCoordsEqTransitionJacobianDet
import Definitions.hex_75.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExactFormsLeClosedForms
import Definitions.hex_d9.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffCoverSpec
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
open CategoryTheory AlgebraicGeometry KaehlerDifferential GlobalTheory.CechDR GlobalTheory.CxForm GlobalTheory.CxPts
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped ContDiff
open GlobalTheory GlobalTheory.PD
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)
variable {A}
variable (A)

theorem GlobalTheory.PD.mem_FSm_iff (p k : ℕ) (c : HSm A k) : c ∈ FSm A p k ↔ hsmEquiv A k c ∈ HolAtlas.HSm.fil A p k := by sorry
