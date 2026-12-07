-- Prove2me | Theorems.hex_60.hex_7a.Thm_GlobalTheory_CompanionTheory_CuspHeight_exists_height_bound
-- name    : GlobalTheory.CompanionTheory.CuspHeight.exists_height_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:28.607121+00:00
-- url     : https://prove2.me/theorems/607ac7d5-d833-5366-a3ac-52872380c03c
-- title:
--   Cusp Height: exists height bound
-- statement:
--   The Cusp Height construction uses the exists height bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnTranslateFd.lean#L135-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnTranslateFd.lean#L135-L165

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_18.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnTranslateFd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology Asymptotics
open scoped MatrixGroups ModularForm Modular ENNReal NNReal Pointwise
open ConjAct
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspHeight

theorem GlobalTheory.CompanionTheory.CuspHeight.exists_height_bound (σ : SL(2, ℤ)) (k A : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ 𝒟,
    ‖((σ 1 0 : ℤ) : ℂ) * (τ : ℂ) + (σ 1 1 : ℤ)‖ ^ k * Ht (σ • τ) ^ A ≤ C * (1 + τ.im) ^ (k + 2 * A) := by sorry
