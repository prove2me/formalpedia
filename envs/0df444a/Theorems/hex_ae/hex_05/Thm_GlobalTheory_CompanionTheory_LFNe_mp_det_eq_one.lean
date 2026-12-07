-- Prove2me | Theorems.hex_ae.hex_05.Thm_GlobalTheory_CompanionTheory_LFNe_mp_det_eq_one
-- name    : GlobalTheory.CompanionTheory.LFNe.mp_det_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:09.480983+00:00
-- url     : https://prove2.me/theorems/ae052bac-f569-59cc-b485-b92448a3835a
-- title:
--   LFNe: mp det eq one
-- statement:
--   The LFNe construction uses the mp det eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalSectionNonvanishing.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalSectionNonvanishing.lean#L26-L32

import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFNe
open Ad3 Ad3.LFS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.LFNe.mp_det_eq_one {h : GL (Fin 2) F} (hh : h ∈ GLnLocal.integralGL F 2) (s : ℂ) :
    mp (GeneralLinearGroup.det h) s = 1 := by sorry
