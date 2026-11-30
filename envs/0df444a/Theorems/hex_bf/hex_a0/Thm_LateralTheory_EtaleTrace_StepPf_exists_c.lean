-- Prove2me | Theorems.hex_bf.hex_a0.Thm_LateralTheory_EtaleTrace_StepPf_exists_c
-- name    : LateralTheory.EtaleTrace.StepPf.exists_c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:30:42.82334+00:00
-- url     : https://prove2.me/theorems/bfa06d88-9616-5235-ac8f-aac5f4928251
-- title:
--   Step Pf: exists c
-- statement:
--   The Step Pf construction uses the exists c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/StepPf.lean#L26-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/StepPf.lean#L26-L56

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_8a.hex_1f.Def_Development_EtaleCohomology_EtaleTrace_StepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.StepPf

theorem LateralTheory.EtaleTrace.StepPf.exists_c {k K : Type} [Field k] [Infinite k] [Field K] [Algebra k K] {n : ℕ}
    (F : MvPolynomial (Fin (n + 1)) k) (hF0 : F ≠ 0) (a : Fin (n + 1) → K) (j0 : Fin (n + 1)) (ha : a j0 ≠ 0) :
    ∃ c : Fin (n + 1) → k, eval c F ≠ 0 ∧ c (Fin.last n) ≠ 0 ∧ ∑ j, a j * algebraMap k K (c j) ≠ 0 := by sorry
