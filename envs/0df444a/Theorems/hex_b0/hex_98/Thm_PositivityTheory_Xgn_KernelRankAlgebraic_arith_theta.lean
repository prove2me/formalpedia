-- Prove2me | Theorems.hex_b0.hex_98.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_arith_theta
-- name    : PositivityTheory.Xgn.KernelRankAlgebraic.arith_theta
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:38:15.240895+00:00
-- url     : https://prove2.me/theorems/b09806b7-7453-430e-8461-ed6e5219041d
-- title:
--   Kernel Rank Algebraic: arith theta
-- statement:
--   The Kernel Rank Algebraic construction uses the arith theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankAlgebraicBound.lean#L363-L395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankAlgebraicBound.lean#L363-L395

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

theorem PositivityTheory.Xgn.KernelRankAlgebraic.arith_theta {E : Type} [Field E] [NumberField E] (p : ℕ) [hp : Fact p.Prime]
    (w : Ideal (𝓞 E)) [hw : w.IsMaximal] (hw0 : w ≠ ⊥) :
    ∃ θ : 𝓞 E, (∀ π ∈ w, ∃ N : ℕ, (p : 𝓞 E) ∣ (π * θ) ^ N) ∧ Ideal.Quotient.mk w θ ≠ 0 ∧
      ∀ y : 𝓞 E ⧸ w, y ≠ 0 → ∃ m : ℕ, y = Ideal.Quotient.mk w θ ^ m := by sorry
