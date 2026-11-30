-- Prove2me | Theorems.hex_52.hex_89.Thm_Formalism_MainNotions_DIV_normDecompositionCond_of_jetConsequence
-- name    : Formalism.MainNotions.DIV.normDecompositionCond_of_jetConsequence
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:25:24.555295+00:00
-- url     : https://prove2.me/theorems/52898ab4-5944-5877-b93e-a62431c1456f
-- title:
--   DIV: norm Decomposition Cond of jet Consequence
-- statement:
--   The DIV construction uses the norm Decomposition Cond of jet Consequence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/NormDecompositionCondOfJetConsequence.lean#L77-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/NormDecompositionCondOfJetConsequence.lean#L77-L110

import Mathlib
import Definitions.hex_dc.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutKapD
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_d1.hex_c2.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_PropositionATypePrimesAdmissible
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_a1.hex_3b.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_NormDecompositionCondOfJetConsequence
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.BasicNotions.DV
variable {D : D7}

theorem Formalism.MainNotions.DIV.normDecompositionCond_of_jetConsequence (L : SizeData₂ D) (EX : ErrX D) (C1 C2 C3 : ℝ) (h : LiftErrorLocal.JetConsequence D L EX C1 C2 C3)
    (hl : ∀ w : D.what₂.places.Pl, SizeData₂.lwP (D.what₂.places.conj w) = SizeData₂.lwP w) : WeightDegreeSizes.NormDecompositionCond D EX := by sorry
