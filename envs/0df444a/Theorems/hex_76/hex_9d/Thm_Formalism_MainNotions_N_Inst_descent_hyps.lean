-- Prove2me | Theorems.hex_76.hex_9d.Thm_Formalism_MainNotions_N_Inst_descent_hyps
-- name    : Formalism.MainNotions.N.Inst.descent_hyps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:51:54.142157+00:00
-- url     : https://prove2.me/theorems/769d770e-9be8-5b18-8917-cbfb02b2430f
-- title:
--   Inst: descent hyps
-- statement:
--   The Inst construction uses the descent hyps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L835-L870
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L835-L870

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Inst
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions.N
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)
variable {i : N.Loc}
variable {r : N.X i → (GE N →* GL (Fin R.nV) (N.O i))}
  {ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))} {π : N.X i} {S : IdempotentChoiceData N i}

theorem Formalism.MainNotions.N.Inst.descent_hyps (hG : GoodCongruenceObjects N r ρ π S) :
    ∃ b : Fin R.t.factorial → (S.X' → N.O i), (∀ k, b k ∈ S.T') ∧
      (∀ f' ∈ S.T', ∃ a : Fin R.t.factorial → (N.X i → N.O i), (∀ k, a k ∈ N.T i) ∧
        f' = ∑ k, (a k ∘ S.p) * b k) ∧
      (∀ x, ∀ a : Fin R.t.factorial → N.O i,
        (∀ x', S.p x' = x → ∑ k, a k * b k x' = 0) → a = 0) := by sorry
