-- Prove2me | Theorems.hex_5b.hex_64.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_modulus_of_mem_tSet
-- name    : GlobalTheory.CompanionTheory.LocalTestVectors.modulus_of_mem_tSet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:51:25.29689+00:00
-- url     : https://prove2.me/theorems/5b64885b-26c7-56fb-8b32-fd1a03092c36
-- title:
--   Local Test Vectors: modulus of mem t Set
-- statement:
--   The Local Test Vectors construction uses the modulus of mem t Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TestVectorNonvanishingLocal.lean#L127-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TestVectorNonvanishingLocal.lean#L127-L133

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
omit [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.LocalTestVectors.modulus_of_mem_tSet {S : Set (GL (Fin 2) F)} (hSK : S ⊆ GL2LocalData.K2 F) {p} (hp : p ∈ tSet S) :
    modulus (p.1 : F) = 1 ∧ modulus (p.2.1 : F) = 1 := by sorry
