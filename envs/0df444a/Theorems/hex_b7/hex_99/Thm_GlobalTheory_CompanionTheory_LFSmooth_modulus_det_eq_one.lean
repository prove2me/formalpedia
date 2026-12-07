-- Prove2me | Theorems.hex_b7.hex_99.Thm_GlobalTheory_CompanionTheory_LFSmooth_modulus_det_eq_one
-- name    : GlobalTheory.CompanionTheory.LFSmooth.modulus_det_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:06:39.252272+00:00
-- url     : https://prove2.me/theorems/b7994467-ec41-5ca0-8a9f-7d82bb08fbb5
-- title:
--   LFSmooth: modulus det eq one
-- statement:
--   The LFSmooth construction uses the modulus det eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalWhittakerSmooth.lean#L13-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalWhittakerSmooth.lean#L13-L28

import Mathlib
import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
import Definitions.hex_20.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalWhittakerSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.LFS
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFSmooth
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.LFSmooth.modulus_det_eq_one {u : GL (Fin 3) F} (hu : u ∈ GLnLocal.integralGL F 3) :
    modulus ((GeneralLinearGroup.det u : Fˣ) : F) = 1 := by sorry
