-- Prove2me | Theorems.hex_8b.hex_03.Thm_GlobalTheory_CompanionTheory_CuspHeight_exists_bound_slash
-- name    : GlobalTheory.CompanionTheory.CuspHeight.exists_bound_slash
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:17.202611+00:00
-- url     : https://prove2.me/theorems/8b03e136-2de3-5487-84eb-8b637af7ef44
-- title:
--   Cusp Height: exists bound slash
-- statement:
--   The Cusp Height construction uses the exists bound slash property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnTranslateFd.lean#L65-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnTranslateFd.lean#L65-L96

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

theorem GlobalTheory.CompanionTheory.CuspHeight.exists_bound_slash (k : ℤ) (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    (f : CuspForm Γ k) (σ : SL(2, ℤ)) (m : ℕ) :
    ∃ F : ℝ, ∀ τ ∈ 𝒟, ‖((f : ℍ → ℂ) ∣[k] σ) τ‖ * (1 + τ.im) ^ m ≤ F := by sorry
