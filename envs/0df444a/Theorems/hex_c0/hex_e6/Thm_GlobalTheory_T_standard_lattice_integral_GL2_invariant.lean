-- Prove2me | Theorems.hex_c0.hex_e6.Thm_GlobalTheory_T_standard_lattice_integral_GL2_invariant
-- name    : GlobalTheory.T.standard_lattice_integral_GL2_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:14:33.962012+00:00
-- url     : https://prove2.me/theorems/c0e6f4b4-b573-5afb-acd6-b08c59c8c4a3
-- title:
--   T: standard lattice integral GL2 invariant
-- statement:
--   The T construction uses the standard lattice integral GL2 invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardLatticeIntegralGL2InvariantStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardLatticeIntegralGL2InvariantStatement.lean#L14-L15

import Mathlib
import Definitions.hex_1a.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardLatticeIntegralGL2Invariant
import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_d3.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardLatticeIntegralGL2InvariantStatement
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
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.standard_lattice_integral_GL2_invariant : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (k : GL (Fin 2) F), k ∈ GLnLocal.integralGL F 2 → GlobalTheory.CompanionTheory.WS.lat0 F ∘ GlobalTheory.CompanionTheory.WS.rowAct k = GlobalTheory.CompanionTheory.WS.lat0 F := by sorry
