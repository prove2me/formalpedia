-- Prove2me | Theorems.hex_9e.hex_d6.Thm_GlobalTheory_RowsOrb_Uniq_decomp_pair
-- name    : GlobalTheory.RowsOrb.Uniq.decomp_pair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:43:11.718707+00:00
-- url     : https://prove2.me/theorems/9ed6aaea-f345-5387-b671-76a69be60489
-- title:
--   Uniq: decomp pair
-- statement:
--   The Uniq construction uses the decomp pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowsEqOfStabilizerConjugateLattices.lean#L99-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowsEqOfStabilizerConjugateLattices.lean#L99-L115

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsEqOfStabilizerConjugateLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowsOrb GlobalTheory.RowsOrb.Uniq
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {h : V →ₗ⋆[K] V →ₗ[K] K} {r : ℕ}

theorem GlobalTheory.RowsOrb.Uniq.decomp_pair (hh : ∀ x y, star (h x y) = h y x) {e f : Fin r → V} (hee : ∀ a b, h (e a) (e b) = 0)
    (hff : ∀ a b, h (f a) (f b) = 0) (hd : ∀ a b, h (e a) (f b) = if a = b then 1 else 0)
    {w w' : V} (hw : ∀ a, h (e a) w = 0 ∧ h (f a) w = 0) (hw' : ∀ a, h (e a) w' = 0 ∧ h (f a) w' = 0)
    (s t s' t' : Fin r → K) :
    h (∑ a, s a • e a + ∑ a, t a • f a + w) (∑ a, s' a • e a + ∑ a, t' a • f a + w') =
      ∑ a, (star (s a) * t' a + star (t a) * s' a) + h w w' := by sorry
