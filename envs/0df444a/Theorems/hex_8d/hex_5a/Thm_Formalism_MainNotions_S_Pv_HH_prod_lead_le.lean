-- Prove2me | Theorems.hex_8d.hex_5a.Thm_Formalism_MainNotions_S_Pv_HH_prod_lead_le
-- name    : Formalism.MainNotions.S.Pv.HH.prod_lead_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:09:03.657127+00:00
-- url     : https://prove2.me/theorems/8d5a5bf8-f9ff-5183-97d7-6c5063cea552
-- title:
--   HH: prod lead le
-- statement:
--   The HH construction uses the prod lead le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/LeadingMinorEmbeddingBound.lean#L137-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/LeadingMinorEmbeddingBound.lean#L137-L155

import Definitions.hex_a3.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_LeadMinorEZhatOMNorm
import Definitions.hex_e2.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductLeHeightBoundTwo
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_fc.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_LeadingMinorEmbeddingBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.HH
open Finset NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.MainNotions.BesselShellMomentBounds
  Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem Formalism.MainNotions.S.Pv.HH.prod_lead_le (Z : GramM D) (b C : ℝ) (hb : 1 ≤ b) (hC : 0 ≤ C) (τ : D.what₂.Tau) :
    ∏ l ∈ Finset.Icc 1 (D.R.rS + 1), max 1 ‖embS D τ (leadMinorE Z l)‖ ≤
      (R1 D * b ^ (C * (D.R.m : ℝ) ^ 2)) ^ (D.R.rS + 1) * Formalism.MainNotions.GramProductBounds.Pt D b C Z τ := by sorry
