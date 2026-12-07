-- Prove2me | Theorems.hex_6e.hex_bd.Thm_GlobalTheory_CompanionTheory_WinertRn_mul_right_unipotent_lower_left
-- name    : GlobalTheory.CompanionTheory.WinertRn.mul_right_unipotent_lower_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:59:00.522696+00:00
-- url     : https://prove2.me/theorems/6ebd1c5c-3cdd-51c5-afb9-bd1fab6a60bc
-- title:
--   Winert Rn: mul right unipotent lower left
-- statement:
--   The Winert Rn construction uses the mul right unipotent lower left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilWhittakerRightUnipotentFormula.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilWhittakerRightUnipotentFormula.lean#L25-L26

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Definitions.hex_35.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerRightUnipotentFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WinertRn
variable {F : Type} [Field F]

theorem GlobalTheory.CompanionTheory.WinertRn.mul_right_unipotent_lower_left (x : F) (g : GL (Fin 2) F) : (g * uni2 x).val 1 0 = g.val 1 0 := by sorry
