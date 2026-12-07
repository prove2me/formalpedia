-- Prove2me | Theorems.hex_51.hex_ac.Thm_GlobalTheory_CompanionTheory_LFTrans_Wp_mul_right
-- name    : GlobalTheory.CompanionTheory.LFTrans.Wp_mul_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:04.829981+00:00
-- url     : https://prove2.me/theorems/51ac88ad-bd1e-57c7-996f-30c3782a4ec2
-- title:
--   LFTrans: Wp mul right
-- statement:
--   The LFTrans construction uses the Wp mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalSectionTranslation.lean#L48-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalSectionTranslation.lean#L48-L59

import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
import Definitions.hex_5a.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFTrans
open Ad3 Ad3.LFS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.LFTrans.Wp_mul_right (ψ : AddChar F Circle) (W' : GL (Fin 2) F → ℂ)
    (Φ : Matrix (Fin 2) (Fin 3) F → ℂ) (h g : GL (Fin 3) F) :
    Wp ψ W' Φ (g * h) = Wp ψ W' (rtr h Φ) g := by sorry
