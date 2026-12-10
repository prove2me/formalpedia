-- Prove2me | Theorems.hex_93.hex_d7.Thm_GlobalTheory_CompanionTheory_RSPlane_exists_K_row
-- name    : GlobalTheory.CompanionTheory.RSPlane.exists_K_row
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T13:59:40.294766+00:00
-- url     : https://prove2.me/theorems/93d70d05-15a5-5d2f-b8b9-ff0e64fe383e
-- title:
--   RSPlane: exists K row
-- statement:
--   The RSPlane construction uses the exists K row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergFifthOfSecond.lean#L158-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergFifthOfSecond.lean#L158-L177

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompSymm
import Definitions.hex_5d.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFifthOfSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open ValuativeRel
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSPlane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RSPlane.exists_K_row {a b : F} (ha : a ∈ 𝒪[F]) (hb : b ∈ 𝒪[F])
    (hu : (a ≠ 0 ∧ a⁻¹ ∈ 𝒪[F]) ∨ (b ≠ 0 ∧ b⁻¹ ∈ 𝒪[F])) :
    ∃ κ ∈ integralGL F 2, ![0, 1] ᵥ* (κ : Matrix (Fin 2) (Fin 2) F) = ![a, b] := by sorry
