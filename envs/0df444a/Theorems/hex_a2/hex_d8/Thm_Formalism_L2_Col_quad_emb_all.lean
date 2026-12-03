-- Prove2me | Theorems.hex_a2.hex_d8.Thm_Formalism_L2_Col_quad_emb_all
-- name    : Formalism.L2.Col.quad_emb_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T05:36:00.503569+00:00
-- url     : https://prove2.me/theorems/a2d8d12f-257b-5d23-a079-52dcf901948a
-- title:
--   Col: quad emb all
-- statement:
--   The Col construction uses the quad emb all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseInst.lean#L106-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseInst.lean#L106-L135

import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_09.hex_80.Def_Formalism_LocalToGlobal_UnitaryNorms_Lemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV
variable (d : ℕ) (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hE : KQ d ≤ LL)

theorem Formalism.L2.Col.quad_emb_all (hd : 0 < d) (φ : KQ d →+* CoF ι LL) :
    (∀ x, φ x = quadInc d ι LL hE x) ∨ ∀ x, φ x = quadInc d ι LL hE (cLL ι (KQ d) x) := by sorry
