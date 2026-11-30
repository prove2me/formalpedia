-- Prove2me | Theorems.hex_70.hex_08.Thm_GlobalTheory_ResSel_AltSpan_symm_of_invariant
-- name    : GlobalTheory.ResSel.AltSpan.symm_of_invariant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:36:20.067263+00:00
-- url     : https://prove2.me/theorems/7008122c-643b-5cf5-af17-b24bc599b3f2
-- title:
--   Alt Span: symm of invariant
-- statement:
--   The Alt Span construction uses the symm of invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanTwoOfGaloisHypothesis.lean#L42-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanTwoOfGaloisHypothesis.lean#L42-L94

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalar
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_89.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_ExistsCycZPowNeOne
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanTwoOfGaloisHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.ResSel GlobalTheory.ResSel.AltSpan
variable {G K : Type} [Group G] [Field K] {r : ℕ} (T : G →* Matrix (Fin r) (Fin r) K)

theorem GlobalTheory.ResSel.AltSpan.symm_of_invariant (hr : Odd r) (ε : G → K) (hspan : Submodule.span K (Set.range T) = ⊤) (σ : G → G)
    (hσ : ∀ g, σ (σ g) = g) (hεσ : ∀ g, ε (σ g) = ε g) (A : Matrix (Fin r) (Fin r) K) (hA : IsUnit A)
    (hAT : ∀ g, (T (σ g))ᵀ * A * T g = ε g • A) :
    Aᵀ = A := by sorry
