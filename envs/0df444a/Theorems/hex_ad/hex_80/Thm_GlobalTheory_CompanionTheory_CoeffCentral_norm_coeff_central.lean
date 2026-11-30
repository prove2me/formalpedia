-- Prove2me | Theorems.hex_ad.hex_80.Thm_GlobalTheory_CompanionTheory_CoeffCentral_norm_coeff_central
-- name    : GlobalTheory.CompanionTheory.CoeffCentral.norm_coeff_central
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:32:18.169126+00:00
-- url     : https://prove2.me/theorems/ad8021ab-1874-5193-bc21-1834311ce518
-- title:
--   Coeff Central: norm coeff central
-- statement:
--   The Coeff Central construction uses the norm coeff central property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LpCoefficientCenterNormPreserved.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LpCoefficientCenterNormPreserved.lean#L8-L17

import Mathlib
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_40.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LpCoefficientCenterNormPreserved
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoeffCentral

theorem GlobalTheory.CompanionTheory.CoeffCentral.norm_coeff_central : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], ∀ (N : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V) (p : ℝ), CoeffLp p π → ∀ z ∈ Subgroup.center (GL (Fin N) k), ∀ (v : V) (l : Module.Dual ℂ V), IsOpen {g : GL (Fin N) k | l ∘ₗ π g = l} → ‖l (π z v)‖ = ‖l v‖ := by sorry
