-- Prove2me | Theorems.hex_61.hex_3a.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_mIw_tSet_pos_finite
-- name    : GlobalTheory.CompanionTheory.LocalTestVectors.mIw_tSet_pos_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:51:32.640971+00:00
-- url     : https://prove2.me/theorems/613a3aea-2c5f-5994-a701-43c166cd45c5
-- title:
--   Local Test Vectors: m Iw t Set pos finite
-- statement:
--   The Local Test Vectors construction uses the m Iw t Set pos finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TestVectorNonvanishingLocal.lean#L135-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TestVectorNonvanishingLocal.lean#L135-L170

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_14.hex_8f.Def_GroundTheory_LocalFields_LocalZetaShell
import Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalTestVectors
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.LocalTestVectors.mIw_tSet_pos_finite (ψ : AddChar F Circle) {S : Set (GL (Fin 2) F)} (hS : IsOpen S)
    (h1 : (1 : GL (Fin 2) F) ∈ S) (hSK : S ⊆ GL2LocalData.K2 F) :
    GL2LocalData.mIw ψ (tSet S) ≠ 0 ∧ GL2LocalData.mIw ψ (tSet S) ≠ ⊤ := by sorry
