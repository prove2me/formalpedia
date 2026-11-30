-- Prove2me | Theorems.hex_62.hex_c1.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_arith_pi
-- name    : PositivityTheory.Xgn.KernelRankAlgebraic.arith_pi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:38:27.464447+00:00
-- url     : https://prove2.me/theorems/62c12f47-fb01-491b-a4e2-99934c5e0580
-- title:
--   Kernel Rank Algebraic: arith pi
-- statement:
--   The Kernel Rank Algebraic construction uses the arith pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankAlgebraicBound.lean#L307-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankAlgebraicBound.lean#L307-L361

import Mathlib
import Definitions.hex_2b.hex_27.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_JordanBasisNilpotent
import Definitions.hex_c9.hex_d0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankAlgebraicBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.KernelRankAlgebraic
open scoped TensorProduct

theorem PositivityTheory.Xgn.KernelRankAlgebraic.arith_pi {E : Type} [Field E] [NumberField E] (p : ℕ) [hp : Fact p.Prime]
    (w : Ideal (𝓞 E)) (hw0 : w ≠ ⊥) :
    ∃ π : 𝓞 E, π ≠ 0 ∧ π ∈ w ∧ ∀ f, Nat.card (𝓞 E ⧸ w) = p ^ f →
      padicValNat p (Algebra.norm ℤ π).natAbs = f := by sorry
