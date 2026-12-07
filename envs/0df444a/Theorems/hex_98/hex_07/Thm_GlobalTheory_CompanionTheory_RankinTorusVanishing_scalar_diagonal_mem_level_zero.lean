-- Prove2me | Theorems.hex_98.hex_07.Thm_GlobalTheory_CompanionTheory_RankinTorusVanishing_scalar_diagonal_mem_level_zero
-- name    : GlobalTheory.CompanionTheory.RankinTorusVanishing.scalar_diagonal_mem_level_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:04.979582+00:00
-- url     : https://prove2.me/theorems/980752da-acc5-5242-b126-ae8024d8c820
-- title:
--   Rankin Torus Vanishing: scalar diagonal mem level zero
-- statement:
--   The Rankin Torus Vanishing construction uses the scalar diagonal mem level zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformTorusVanishing.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformTorusVanishing.lean#L50-L56

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a4.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformTorusVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinTorusVanishing
open Ad3 Ad3.R
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.RankinTorusVanishing.scalar_diagonal_mem_level_zero {u : Fˣ} (hu : ord (u : F) = 0) : dg2 u 1 ∈ integralGL F 2 := by sorry
