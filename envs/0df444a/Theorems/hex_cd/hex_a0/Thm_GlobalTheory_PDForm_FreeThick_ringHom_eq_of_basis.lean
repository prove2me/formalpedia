-- Prove2me | Theorems.hex_cd.hex_a0.Thm_GlobalTheory_PDForm_FreeThick_ringHom_eq_of_basis
-- name    : GlobalTheory.PDForm.FreeThick.ringHom_eq_of_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:35:52.906263+00:00
-- url     : https://prove2.me/theorems/cda08e5a-3cae-586c-ae76-48061ac9b5ae
-- title:
--   Free Thick: ring Hom eq of basis
-- statement:
--   The Free Thick construction uses the ring Hom eq of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFreeCrystallineThickeningOneElementLevel.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFreeCrystallineThickeningOneElementLevel.lean#L22-L30

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_a7.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftAndAugmentationMap
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPdPoly
import Definitions.hex_fd.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDPMorphismOfIsStd
import Definitions.hex_15.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FilProperties
import Definitions.hex_7c.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FilIsSubDPIdeal
import Definitions.hex_41.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientSubDPIdeal
import Definitions.hex_98.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsStdStatement
import Definitions.hex_ef.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltrationIdealLeMapOfIsDPMorphismStatement
import Definitions.hex_bd.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareLemmaTruncatedDivPowerPolyOneVariableStatement
import Definitions.hex_5f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFreeCrystallineThickeningOneElementLevel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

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
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm GlobalTheory.PDForm.FreeThick

theorem GlobalTheory.PDForm.FreeThick.ringHom_eq_of_basis {B C : Type} [CommRing B] [CommRing C] (Q : PDPoly B) {f g : Q.P →+* C}
    (h1 : ∀ b, f (algebraMap B Q.P b) = g (algebraMap B Q.P b)) (h2 : ∀ k, f (Q.e k) = g (Q.e k)) : f = g := by sorry
