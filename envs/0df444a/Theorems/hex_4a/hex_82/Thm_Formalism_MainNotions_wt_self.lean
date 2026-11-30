-- Prove2me | Theorems.hex_4a.hex_82.Thm_Formalism_MainNotions_wt_self
-- name    : Formalism.MainNotions.wt_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T18:29:04.956742+00:00
-- url     : https://prove2.me/theorems/4a8278d1-20ef-5774-b370-023e7658d072
-- title:
--   Main Notions: wt self
-- statement:
--   The Main Notions construction uses the wt self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/FamCore.lean#L27-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/FamCore.lean#L27-L45

import Definitions.hex_8c.hex_46.Def_Formalism_SharpRestriction_DFam
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions NumberField

theorem Formalism.MainNotions.wt_self {D : D7} (L : SizeData₂ D) (TTn : Finset ℕ) (bTop : ℝ) (hTT : D.host.TT.image Formalism.HC.Frame.A.val = TTn)
    (hb : ∀ t : D.host.TT, (L.bT t : ℝ) ≤ bTop) :
    ∃ a b : ℕ → ℤ, (∀ t ∈ TTn, aWin L (a t) ∧ L.sc.b' ≤ (b t : ℝ) ∧ (b t : ℝ) ≤ bTop) ∧
      ∀ t : D.host.TT, a (t : D.R.A).val = L.aT t ∧ b (t : D.R.A).val = L.bT t := by sorry
