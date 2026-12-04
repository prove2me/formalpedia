-- Prove2me | Theorems.hex_7d.hex_25.Thm_GlobalTheory_RowsOrb_Uniq_pair_sum_e
-- name    : GlobalTheory.RowsOrb.Uniq.pair_sum_e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:49:37.535543+00:00
-- url     : https://prove2.me/theorems/7d25a9c6-0d3e-5463-9c6c-efe27fab7e37
-- title:
--   Uniq: pair sum e
-- statement:
--   The Uniq construction uses the pair sum e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowsEqOfStabilizerConjugateLattices.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowsEqOfStabilizerConjugateLattices.lean#L37-L39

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
  (h : V →ₗ⋆[K] V →ₗ[K] K) {r : ℕ}
variable {h}

theorem GlobalTheory.RowsOrb.Uniq.pair_sum_e {e c : Fin r → V} (hd : ∀ a b, h (c a) (e b) = if a = b then 1 else 0)
    (s : Fin r → K) (b : Fin r) : h (c b) (∑ a, s a • e a) = s b := by sorry
