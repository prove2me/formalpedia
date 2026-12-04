-- Prove2me | Theorems.hex_a1.hex_85.Thm_GlobalTheory_ZH_AdaptedSpan_exists_comb
-- name    : GlobalTheory.ZH.AdaptedSpan.exists_comb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:01:49.85357+00:00
-- url     : https://prove2.me/theorems/a18547f3-a10d-5191-a718-efacad08225b
-- title:
--   Adapted Span: exists comb
-- statement:
--   The Adapted Span construction uses the exists comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SecScalIffPullAb.lean#L62-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SecScalIffPullAb.lean#L62-L123

import Mathlib
import Definitions.hex_6a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsBasisB
import Definitions.hex_16.hex_96.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SvalEqZeroOfExpandsAt
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_9d.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecScalIffPullAb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.AdaptedSpan
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FieldBaseChange GlobalTheory.PullbackValuation GlobalTheory.IntegralCombination
variable {V : Type} [CommRing V] [IsDomain V] {I : Ideal V} {D : DegData V I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing V)))} {G : Over (Spec (CommRingCat.of V))} [GrpObj G]
  [IsCommMonObj G]
open Classical

theorem GlobalTheory.ZH.AdaptedSpan.exists_comb (hG : GlobalFnsSt) (U : Unif I D A G) {k : ℕ} (hk : 1 ≤ k) {J : Type} [Fintype J]
    (σ : J → SecG U.toUnifPre k) (cls : J → D.toPre.X) (f : J → ∀ α, SecAb D.toPre k α)
    (h₂ : ∀ i i', (∃ m, cls i = cls i' + k • m) → cls i = cls i') (h₃ : ∀ α, ∃ i m, α = cls i + k • m)
    (h₄ : ∀ i e, U.toUnifPre.ExpandsAt e k (σ i) (f i))
    (h₅ : ∀ i, ∃ s : Fam D.toPre (FractionRing V) k, FamOf D.toPre _ (f i) s)
    (h₆ : ∀ i α, (∀ m, α ≠ cls i + k • m) → ∀ j, LB.Sec.f (f i α) j = 0)
    (h₇ : ∀ i₀, IsBasisB D.toPre (fun i : {i // cls i = cls i₀} => f i (cls i₀)))
    (s : SecGen U.toUnifPre k) : ∃ a : J → FractionRing V, s = ∑ i, a i • toGen U.toUnifPre k (σ i) := by sorry
