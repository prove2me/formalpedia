-- Prove2me | Theorems.hex_88.hex_68.Thm_GlobalTheory_LocM_IsKF_not_one
-- name    : GlobalTheory.LocM.IsKF.not_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T12:05:54.148163+00:00
-- url     : https://prove2.me/theorems/886832ce-de25-50c6-b2e7-3c2bb272047b
-- title:
--   Is KF: not one
-- statement:
--   The Is KF construction uses the not one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ThetaSqMulSqrtEtaSq.lean#L207-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ThetaSqMulSqrtEtaSq.lean#L207-L220

import Mathlib
import Definitions.hex_94.hex_62.Def_Formalism_LocalToGlobal_LatticeGeometry_AmpleOnAbelianBase
import Definitions.hex_1b.hex_02.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_SameObj
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRootOfKeyFormula
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRuleOneOfKeyFormula
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Definitions.hex_76.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInNormalFormAndArchimedeanConstant
import Definitions.hex_ca.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ChiGen
import Definitions.hex_e2.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInNormalAt
import Definitions.hex_6b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBPair
import Definitions.hex_c3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRescale
import Definitions.hex_9c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyDataDescendCountableSubrings
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueIndependentNormalForm
import Definitions.hex_5b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaKeyRuleValuationUnitOfFunctorial
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_FamUnit
import Definitions.hex_84.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_FamHomogOfHomog
import Definitions.hex_dc.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaKeyRuleValuationUnitOfFunctorialStatement
import Definitions.hex_17.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KeyFormulaPowAndDegree
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NonemptyRingHomComplex
import Definitions.hex_ef.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TorusAlgebraicHolds
import Definitions.hex_46.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KeyFormulaAndKeyCore
import Definitions.hex_c9.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaSqMulSqrtEtaSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.KeyPow GlobalTheory.KeyCl
noncomputable section
open GlobalTheory GlobalTheory.LocM
open GlobalTheory.LocM.IsKF
variable {g c : ℕ} {κ κ' : Rule}

theorem GlobalTheory.LocM.IsKF.not_one (hg : 1 ≤ g) (hc : 1 ≤ c) : ¬ IsKF g c (fun _ _ _ _ => 1) := by sorry
