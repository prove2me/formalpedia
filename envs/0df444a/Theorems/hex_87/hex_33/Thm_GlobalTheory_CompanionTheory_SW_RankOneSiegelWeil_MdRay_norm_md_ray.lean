-- Prove2me | Theorems.hex_87.hex_33.Thm_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_MdRay_norm_md_ray
-- name    : GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.MdRay.norm_md_ray
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:50:34.351485+00:00
-- url     : https://prove2.me/theorems/87335b4b-9c31-54b9-b8c7-dbc75c880c03
-- title:
--   Md Ray: norm md ray
-- statement:
--   The Md Ray construction uses the norm md ray property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RayNormAndModuleFormula.lean#L27-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RayNormAndModuleFormula.lean#L27-L41

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_6e.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RayNormAndModuleFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter PositivityTheory.Rg.Base1 GroundTheory.Global GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil
open scoped TensorProduct ENNReal NNReal Matrix Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.MdRay

theorem GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.MdRay.norm_md_ray : ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → ∀ θ : ℝ →+* Ainf F,
    Continuous θ → ∀ r, IsRay θ r → (∀ (ε : ℝ) (w : InfinitePlace F), ‖θ ε w‖ = |ε|) ∧
      ∀ δ : ℝ, 0 < δ → md (r δ) = δ ^ Module.finrank ℚ F := by sorry
