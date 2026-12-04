-- Prove2me | Theorems.hex_be.hex_4b.Thm_Formalism_MainNotions_flipTwoThree_ColValG_lcvInf_eq
-- name    : Formalism.MainNotions.flipTwoThree.ColValG.lcvInf_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:28:01.26582+00:00
-- url     : https://prove2.me/theorems/be4bee4d-d52e-5553-ad91-c0f385be39ef
-- title:
--   Col Val G: lcv Inf eq
-- statement:
--   The Col Val G construction uses the lcv Inf eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TotallyPositiveTraceGeOfNormDiscr.lean#L1153-L1175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TotallyPositiveTraceGeOfNormDiscr.lean#L1153-L1175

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

theorem Formalism.MainNotions.flipTwoThree.ColValG.lcvInf_eq {LL : Type} [Field LL] [NumberField LL] [StarRing LL] {Pl : Rows.Places LL}
    {Tau : Type} [Fintype Tau] {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {f n T q : ℕ}
    {C : Type} [Fintype C] {Lc : C → Submodule (𝓞 E) S.V} {lam : Tau → DomWeight n} {A : HLat LL}
    (hH : ColHyp Pl S f n T Lc) (h : ColValG Pl Tau S n q C Lc lam A) (c : C) (τ : Tau)
    {j : ℕ} (x : Fin j → S.V) (hdet : (Matrix.of fun a b => S.hT (x a) (x b)).det ≠ 0)
    (hpos : ∀ v : InfinitePlace LL, ∃ r : ℝ, 0 < r ∧
      v.embedding (h.rho τ (Matrix.of fun a b => S.hT (x a) (x b)).det) = (r : ℂ)) :
    Formalism.LFunctionChainParameters.LLcv.lcvInf (h.Q c τ).b (h.Q c τ).X (fun a => h.bc c τ (x a)) =
      (1 / (finrank ℚ E : ℝ)) *
        Real.log |((Algebra.norm ℚ (Matrix.of fun a b => S.hT (x a) (x b)).det : ℚ) : ℝ)| := by sorry
