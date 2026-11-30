-- Prove2me | Theorems.hex_bb.hex_13.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mul
-- name    : Formalism.L2.FormalSeriesBounds.EqOn.mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T00:30:52.147487+00:00
-- url     : https://prove2.me/theorems/bb13d26f-a64a-49a6-af2e-634439a7a91c
-- title:
--   Eq On: mul
-- statement:
--   The Eq On construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/LeafHolds.lean#L22-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/LeafHolds.lean#L22-L34

import Definitions.hex_f6.hex_c0.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValCut
import Definitions.hex_0e.hex_ec.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieJet
import Definitions.hex_1d.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_LeafHolds
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul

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

theorem Formalism.L2.FormalSeriesBounds.EqOn.mul {A : Set σ} {F G F' G' : MvPowerSeries σ K} (h : EqOn A F G) (h' : EqOn A F' G') :
    EqOn A (F * F') (G * G') := by sorry
