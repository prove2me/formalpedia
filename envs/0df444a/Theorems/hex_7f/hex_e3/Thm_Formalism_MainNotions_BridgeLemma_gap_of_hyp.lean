-- Prove2me | Theorems.hex_7f.hex_e3.Thm_Formalism_MainNotions_BridgeLemma_gap_of_hyp
-- name    : Formalism.MainNotions.BridgeLemma.gap_of_hyp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:10:42.659535+00:00
-- url     : https://prove2.me/theorems/7fe37149-1461-5db7-8cda-dfb15f0fceb9
-- title:
--   Bridge Lemma: gap of hyp
-- statement:
--   The Bridge Lemma construction uses the gap of hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SmoothBigCellSectionsExist.lean#L283-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SmoothBigCellSectionsExist.lean#L283-L310

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_54.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalVolumePositivity
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.S.LocalFrameAxioms Formalism.MainNotions.LocalBesselAndTopKernel Formalism.QuantumDeterminants NumberField IsDedekindDomain ValuativeRel
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.MainNotions.BridgeLemma.gap_of_hyp {large₂ : SizeData₂ D} {CA C0 C' Cl Cg cb Cu cT CT : ℝ} (hH : hyp D large₂ C0 C' Cl Cg cb Cu cT CT)
    (hCl : 8 ≤ Cl) (hm8 : (8 : ℝ) ≤ D.R.m) (hCA : 128 * |CA| ≤ D.R.m) (τ : D.what₂.Tau) :
    GapAtLeast (epsSH D.R) (lamSH D.R (D.hc τ))
      (CA * (D.R.m : ℝ) ^ ((9 : ℝ) / 2) * (Nlet D 5 * (D.R.r : ℝ) ^ 2 + (D.R.r : ℝ) ^ 3)) := by sorry
