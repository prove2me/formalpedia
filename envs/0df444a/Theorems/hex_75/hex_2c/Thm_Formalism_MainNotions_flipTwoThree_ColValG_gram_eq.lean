-- Prove2me | Theorems.hex_75.hex_2c.Thm_Formalism_MainNotions_flipTwoThree_ColValG_gram_eq
-- name    : Formalism.MainNotions.flipTwoThree.ColValG.gram_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:14:57.219088+00:00
-- url     : https://prove2.me/theorems/752c8d21-4787-569c-9894-3be384467cdb
-- title:
--   Col Val G: gram eq
-- statement:
--   The Col Val G construction uses the gram eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TotallyPositiveTraceGeOfNormDiscr.lean#L1065-L1110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TotallyPositiveTraceGeOfNormDiscr.lean#L1065-L1110

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Module NumberField Formalism.BasicNotions IsDedekindDomain

theorem Formalism.MainNotions.flipTwoThree.ColValG.gram_eq {LL : Type} [Field LL] [NumberField LL] [StarRing LL] {Pl : Rows.Places LL}
    {Tau : Type} [Fintype Tau] {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {f n T q : ℕ}
    {C : Type} [Fintype C] {Lc : C → Submodule (𝓞 E) S.V} {lam : Tau → DomWeight n} {A : HLat LL}
    (hH : ColHyp Pl S f n T Lc) (h : ColValG Pl Tau S n q C Lc lam A) (c : C) (τ : Tau)
    (v : InfinitePlace LL) (y y' : S.V) :
    Formalism.HermitianLatticesTheory.majAt (h.Q c τ).b (h.Q c τ).X v (h.bc c τ y) (h.bc c τ y') =
      v.embedding (h.rho τ (S.hT y y')) := by sorry
