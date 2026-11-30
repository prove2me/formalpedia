-- Prove2me | Theorems.hex_b2.hex_68.Thm_BaseChangeColon_subst_multiset
-- name    : BaseChangeColon.subst_multiset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:24:33.447573+00:00
-- url     : https://prove2.me/theorems/b2687be4-0320-4319-8eac-1da7ceb46740
-- title:
--   Base Change Colon: subst multiset
-- statement:
--   The Base Change Colon construction uses the subst multiset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/ProdMapToMultiset.lean#L73-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/ProdMapToMultiset.lean#L73-L112

import Mathlib
import Definitions.hex_27.hex_49.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProdMapToMultiset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open BaseChangeColon
noncomputable section
variable {σ σ' G : Type}

theorem BaseChangeColon.subst_multiset [AddCommGroup G] [Fintype σ] (d : ℕ) (n : List G → ℝ)
    (hp : ∀ l l', l.Perm l' → n l = n l')
    (ha : ∀ b b' l, l.length + 1 = d → n ((b + b') :: l) = n (b :: l) + n (b' :: l))
    (cls : σ → G) (M : σ' → σ → ℤ) (s : Multiset σ') :
    ∀ Q : List G, s.card + Q.length = d →
      n ((s.map fun t => ∑ i, M t i • cls i).toList ++ Q) =
        evL (fun μ => n ((μ.toMultiset.map cls).toList ++ Q))
          (s.map fun t => ∑ i, (C (M t i : ℝ) * X i : MvPolynomial σ ℝ)).prod := by sorry
