-- Prove2me | Theorems.hex_56.hex_e7.Thm_GlobalTheory_CompanionTheory_SphTheta_UnramQuad_ord_unifUnit_of_residueCard_eq_sq
-- name    : GlobalTheory.CompanionTheory.SphTheta.UnramQuad.ord_unifUnit_of_residueCard_eq_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:31.140431+00:00
-- url     : https://prove2.me/theorems/56e71e8e-8e31-54f5-9d2a-11c33e54513f
-- title:
--   Unram Quad: ord unif Unit of residue Card eq sq
-- statement:
--   The Unram Quad construction uses the ord unif Unit of residue Card eq sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticExtensionValuation.lean#L15-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticExtensionValuation.lean#L15-L30

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Definitions.hex_c0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticExtensionValuation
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.UnramQuad

theorem GlobalTheory.CompanionTheory.SphTheta.UnramQuad.ord_unifUnit_of_residueCard_eq_sq : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] [CharZero F] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E], Module.finrank F E = 2 → Continuous (algebraMap F E) → residueCard E = residueCard F ^ 2 → GroundTheory.LocalField.ord (algebraMap F E (unifUnit F : F)) = 1 := by sorry
