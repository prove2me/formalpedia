-- Prove2me | Theorems.hex_6d.hex_f2.Thm_CrystallineSemistableComparison_D_powers_abs
-- name    : CrystallineSemistableComparison.D.powers_abs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:48:34.984148+00:00
-- url     : https://prove2.me/theorems/6df20bc0-bafe-52ef-9175-cd4b1ec2ab61
-- title:
--   D: powers abs
-- statement:
--   The D construction uses the powers abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/ExactUpToSpan.lean#L119-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/ExactUpToSpan.lean#L119-L148

import Mathlib
import Definitions.hex_82.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_PfFrom
import Definitions.hex_9b.hex_32.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_TestOfPre
import Definitions.hex_6e.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ExactUpToSpan
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison.CH
universe v' u'
open CrystallineSemistableComparison CrystallineSemistableComparison.D

theorem CrystallineSemistableComparison.D.powers_abs {R : Type} [CommRing R] [IsDomain R] [ValuationRing R] (p : ℕ) [Fact p.Prime]
    {T : Type u'} [Category.{v'} T] (j : T ⥤ PfC p R)
    (r : ℕ → R) (hr : IsRt p r) (hdiv : ∀ a : R, a ≠ 0 → ∃ M : ℕ, a ∣ r 0 ^ M)
    (N : Type) [AddCommGroup N] [Module R N]
    (A : PfC p R) (B : Type) [CommRing B] [Algebra R B] [Algebra A.obj B] [IsScalarTower R A.obj B] (hB : Pf p B)
    (hC : Cov p (fun k => algebraMap R A.obj (r k)) B)
    (H1 : ∀ (t : T) (x : A ⟶ j.obj t), ∃ y : pfOb (R := R) B hB ⟶ j.obj t, pfFrom A B hB ≫ y = x)
    (H3 : ∃ (t₀ : T) (g : pfOb (R := R) B hB ⟶ j.obj t₀),
      (∀ (t : T) (y : pfOb (R := R) B hB ⟶ j.obj t), ∃! φ : t₀ ⟶ t, g ≫ j.map φ = y) ∧
      Almost (Ideal.span (Set.range r)) ((tensF p R N).map g).hom) :
    ∃ P : Powers j A, P.Good j (tensF p R N) (Ideal.span (Set.range r)) := by sorry
