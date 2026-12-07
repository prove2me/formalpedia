-- Prove2me | Theorems.hex_8f.hex_b3.Thm_GlobalTheory_CompanionTheory_GJTwo_PhkS_phk_eq_zero_of_shift
-- name    : GlobalTheory.CompanionTheory.GJTwo.PhkS.phk_eq_zero_of_shift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:52:07.311604+00:00
-- url     : https://prove2.me/theorems/8fb3cc17-58ff-5e9d-9e91-086898a9f350
-- title:
--   Phk S: phk eq zero of shift
-- statement:
--   The Phk S construction uses the phk eq zero of shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelBoundedCompactSupport.lean#L121-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelBoundedCompactSupport.lean#L121-L147

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_88.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Row1
import Definitions.hex_f6.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelBoundedCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJTwo GlobalTheory.CompanionTheory.GJTwo.PhkS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GJTwo.PhkS.phk_eq_zero_of_shift {ψ : AddChar F Circle} {Φ : Matrix (Fin 2) (Fin 2) F → ℂ} {t : F}
    {r₂ : Fin 2 → F} (z : Fin 2 → F) (hz : ∀ r, Φ (what₂ (r + z) r₂) = Φ (what₂ r r₂))
    (hne : ψ⁻¹ (z 1 / r₂ 1 - t * (z 0 * r₂ 1 - z 1 * r₂ 0)) ≠ 1) : phk ψ Φ t r₂ = 0 := by sorry
