-- Prove2me | Theorems.hex_d8.hex_78.Thm_Formalism_L2_FormalSeriesBounds_EqOn_jet
-- name    : Formalism.L2.FormalSeriesBounds.EqOn.jet
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T00:31:24.022054+00:00
-- url     : https://prove2.me/theorems/d87850b8-a35d-4135-a258-49a20f89d7c5
-- title:
--   Eq On: jet
-- statement:
--   The Eq On construction uses the jet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/LeafHolds.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/LeafHolds.lean#L55-L58

import Definitions.hex_f6.hex_c0.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValCut
import Definitions.hex_0e.hex_ec.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieJet
import Definitions.hex_1d.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_LeafHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
variable {K : Type} [Field K] {σ : Type}

theorem Formalism.L2.FormalSeriesBounds.EqOn.jet {A : Set σ} {F G : MvPowerSeries σ K} (h : EqOn A F G) (P : MvPolynomial σ K)
    (hP : ∀ μ ∈ P.support, (↑μ.support : Set σ) ⊆ A) : jetAt0 P F = jetAt0 P G := by sorry
