-- Prove2me | Theorems.hex_d5.hex_df.Thm_Formalism_L2_DIV_Cons_lamSizeAt_record
-- name    : Formalism.L2.DIV.Cons.lamSizeAt_record
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:34:40.593175+00:00
-- url     : https://prove2.me/theorems/d5df74c5-bceb-5e7a-8a55-cf0ab6089e1c
-- title:
--   Cons: lam Size At record
-- statement:
--   The Cons construction uses the lam Size At record property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityConstruction/RBLam.lean#L116-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityConstruction/RBLam.lean#L116-L127

import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_9c.hex_ce.Def_Formalism_LocalToGlobal_Divisibility_ZscOfNum
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_65.hex_1f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GZeroLogBound
import Definitions.hex_54.hex_a0.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBLam
import Theorems.hex_64.hex_91.Thm_GZeroLogBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Cons
open Formalism.L2.DIV
variable {D : D7}

theorem Formalism.L2.DIV.Cons.lamSizeAt_record {G : Type} [Group G] [Fintype G] (L : SizeData₂ D) (hSG : SizeG L) (hSC : SizeCond L) (Del h0 : ℕ)
    (Nc : ℝ) (hNc : 0 ≤ Nc) (hc : Fintype.card G = D.what₂.restRowsFiniteGroupCard) (s : ℕ) (cs : ℝ)
    (hs : Real.log (s : ℝ) ≤ cs * ((D.R.m : ℝ) * (ofRecord D L Del h0).unitE Nc)) :
    LamSizeAt (G := G) (ofRecord D L Del h0) Nc s (2 + cs) := by sorry
