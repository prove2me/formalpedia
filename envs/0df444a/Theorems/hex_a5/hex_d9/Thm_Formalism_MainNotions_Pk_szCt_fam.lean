-- Prove2me | Theorems.hex_a5.hex_d9.Thm_Formalism_MainNotions_Pk_szCt_fam
-- name    : Formalism.MainNotions.Pk.szCt_fam
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:23:11.218822+00:00
-- url     : https://prove2.me/theorems/a5d92237-3ab4-5190-ad10-3b2e2bb6a432
-- title:
--   Pk: sz Ct fam
-- statement:
--   The Pk construction uses the sz Ct fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/SumOverPrimesHypotheses.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/SumOverPrimesHypotheses.lean#L30-L36

import Definitions.hex_d0.hex_35.Def_Formalism_SharpRestriction_SmoothDesignExistence_ProvedFamilyStatementClosed
import Definitions.hex_f4.hex_91.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers
import Definitions.hex_f6.hex_f0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSab
import Definitions.hex_4a.hex_18.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitAdmissibleOfSplitBound
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_56.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_JointsTw
import Definitions.hex_12.hex_42.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_GenericFramesLetters
import Definitions.hex_13.hex_b7.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_UniformBoundAllData
import Definitions.hex_4c.hex_91.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LogbAddOneNonneg
import Definitions.hex_9e.hex_0b.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LocalBoundElevenComparison
import Definitions.hex_92.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_OrbitEntryBounds
import Definitions.hex_44.hex_d3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SzConstantTerm
import Definitions.hex_01.hex_89.Def_Formalism_PeriodIntegrals_SzCt
import Definitions.hex_45.hex_f2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SzEatI
import Definitions.hex_8a.hex_47.Def_Formalism_PeriodIntegrals_SzEatI
import Definitions.hex_5a.hex_e9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PrimeLogOverP
import Definitions.hex_21.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_SixteenLeMulOfStdOfHypOfHyp0
import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_e1.hex_0d.Def_Formalism_SharpRestriction_SmoothDesignExistence_SumOverPrimesHypotheses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions
open Formalism.MainNotions.G

theorem Formalism.MainNotions.Pk.szCt_fam {eps : ℝ} (Fm : FamP eps) : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (i : Fm.Ix x),
    ∀ j ∈ SizeData₂.lifts (Fm.D x i), ∀ u : (Fm.D x i).what₂.Word, ∑ t : HH (Fm.D x i), ctD (Fm.D x i) u j t ≤
      2 * ((Fm.D x i).host.TT.card : ℝ) * (Fm.L x i).sc.b + 2 * ((Fm.D x i).R.f : ℝ) * (Fm.D x i).R.k * (Fm.L x i).sc.b' := by sorry
