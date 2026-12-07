-- Prove2me | Theorems.hex_8d.hex_1d.Thm_Ad3_SchwartzSpaceL2_PFe_fourier_mem
-- name    : Ad3.SchwartzSpaceL2.PFe.fourier_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:56.36262+00:00
-- url     : https://prove2.me/theorems/8d1d6ee6-2a18-5a28-9247-f3a8c8bbad91
-- title:
--   PFe: fourier mem
-- statement:
--   The PFe construction uses the fourier mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/CharacterInverseIdentitySecond.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/CharacterInverseIdentitySecond.lean#L60-L62

import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_e1.hex_b8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_CharacterInverseIdentitySecond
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
open scoped ValuativeRel
set_option linter.unusedSectionVars false
open Ad3 Ad3.SchwartzSpaceL2 Ad3.SchwartzSpaceL2.PFe
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem Ad3.SchwartzSpaceL2.PFe.fourier_mem {ψ : AddChar F Circle} (hψ : IsStd ψ) {f : F → ℂ} (hf : f ∈ schwartzBruhat F) :
    localFourier (selfDualMeasure ψ) ψ f ∈ schwartzBruhat F := by sorry
