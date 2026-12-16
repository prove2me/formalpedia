-- Prove2me | Theorems.hex_90.hex_14.Thm_GlobalTheory_PolFan_FaceSub_eq_zero_of_toReal_eq_zero
-- name    : GlobalTheory.PolFan.FaceSub.eq_zero_of_toReal_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:13:12.563673+00:00
-- url     : https://prove2.me/theorems/90142b04-d41b-5aad-bba2-75934122ebbe
-- title:
--   Face Sub: eq zero of to Real eq zero
-- statement:
--   The Face Sub construction uses the eq zero of to Real eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqSubfamilyOfFaceSimplicialConePrimitive.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqSubfamilyOfFaceSimplicialConePrimitive.lean#L25-L29

import Mathlib
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_02.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAdmissibleFanOfCellMultOneCMField
import Definitions.hex_3f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfPrimitiveBalancedFormSameRealRayStatement
import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqSubfamilyOfFaceSimplicialConePrimitive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.FaceSub
variable {X : Type} [AddCommGroup X]

theorem GlobalTheory.PolFan.FaceSub.eq_zero_of_toReal_eq_zero {β : LinearMap.BilinForm ℤ X} (h : toReal β = 0) : β = 0 := by sorry
