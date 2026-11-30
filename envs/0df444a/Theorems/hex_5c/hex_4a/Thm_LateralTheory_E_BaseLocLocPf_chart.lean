-- Prove2me | Theorems.hex_5c.hex_4a.Thm_LateralTheory_E_BaseLocLocPf_chart
-- name    : LateralTheory.E.BaseLocLocPf.chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:32:44.782353+00:00
-- url     : https://prove2.me/theorems/5c4aad59-06e4-5a05-8b4a-32a3b990c845
-- title:
--   Base Loc Loc Pf: chart
-- statement:
--   The Base Loc Loc Pf construction uses the chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BaseLocLocPf.lean#L31-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BaseLocLocPf.lean#L31-L78

import Definitions.hex_ed.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_AlgebraicIntegralClosure
import Definitions.hex_4b.hex_2d.Def_Development_EtaleCohomology_EtaleSheaves_BaseLocLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.BaseLocLocPf

theorem LateralTheory.E.BaseLocLocPf.chart {Z S : Scheme.{0}} (c : Z ⟶ S) (x : S) (W : (pullback c (S.fromSpecStalk x) : Scheme.{0}).Opens)
    (y : (pullback c (S.fromSpecStalk x) : Scheme.{0})) (hy : y ∈ W) :
    ∃ U : (pullback c (S.fromSpecStalk x) : Scheme.{0}).Opens, y ∈ U ∧ U ≤ W ∧
    ∃ V : Z.Opens, IsAffineOpen V ∧ (V : Set Z).Nonempty ∧
    ∃ f : Γ(Z, V) →+* Γ((pullback c (S.fromSpecStalk x) : Scheme.{0}), U), ∃ M : Submonoid Γ(Z, V),
      @IsLocalization _ _ M _ _ f.toAlgebra := by sorry
