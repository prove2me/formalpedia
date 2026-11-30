-- Prove2me | Theorems.hex_9f.hex_3d.Thm_GlobalTheory_UnApprox_exists_seq
-- name    : GlobalTheory.UnApprox.exists_seq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:35:26.952004+00:00
-- url     : https://prove2.me/theorems/9f3d5e86-6a39-5c12-9ab6-639bb3428a2e
-- title:
--   Un Approx: exists seq
-- statement:
--   The Un Approx construction uses the exists seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/StrongApproximationUnitaryCongruence.lean#L149-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/StrongApproximationUnitaryCongruence.lean#L149-L175

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.UnApprox
open Filter Topology IsDedekindDomain
noncomputable section
variable {K : Type} [Field K] {r : ℕ}
variable [StarRing K]

theorem GlobalTheory.UnApprox.exists_seq [CharZero K] {G : Matrix (Fin r) (Fin r) K} (hG : Gᴴ = G) (hd : G.det ≠ 0)
    (A : Matrix (Fin r) (Fin r) K) (e : ℕ → K) :
    ∃ g : ℕ → Matrix (Fin r) (Fin r) K, (∀ k, g k * G * (g k)ᴴ = G) ∧
      ∀ w : AbsoluteValue K ℝ, Tendsto (fun k => w (e k - 1)) atTop (𝓝 0) →
        Tendsto (fun k => w (star (e k))) atTop (𝓝 0) →
        ∀ i j, Tendsto (fun k => w (g k i j - A i j)) atTop (𝓝 0) := by sorry
