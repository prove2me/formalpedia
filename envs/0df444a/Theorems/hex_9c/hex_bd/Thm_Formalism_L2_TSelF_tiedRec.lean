-- Prove2me | Theorems.hex_9c.hex_bd.Thm_Formalism_L2_TSelF_tiedRec
-- name    : Formalism.L2.TSelF.tiedRec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:17:52.247156+00:00
-- url     : https://prove2.me/theorems/9cbdddb4-e53e-532f-b5d9-229b2a98da77
-- title:
--   TSel F: tied Rec
-- statement:
--   The TSel F construction uses the tied Rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ThresholdSelection.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ThresholdSelection.lean#L14-L16

import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_ClassRec
import Definitions.hex_35.hex_7d.Def_Formalism_LocalToGlobal_ThresholdSelection
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open Formalism Formalism.L2

theorem Formalism.L2.TSelF.tiedRec {eps : ℝ} {Fm : FamP eps} (s : TSelF Fm) :
    ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, TiedRec (Fm.ex x hx i) := by sorry
