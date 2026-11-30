-- Prove2me | Theorems.hex_b9.hex_f9.Thm_Formalism_MainNotions_DIV_Conj_valuation_conj
-- name    : Formalism.MainNotions.DIV.Conj.valuation_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:24:40.658019+00:00
-- url     : https://prove2.me/theorems/b9f977c6-1df6-509a-aea5-9db587ad5778
-- title:
--   Conj: valuation conj
-- statement:
--   The Conj construction uses the valuation conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/NormDecompositionCondOfJetConsequence.lean#L19-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/NormDecompositionCondOfJetConsequence.lean#L19-L31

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
open Formalism.MainNotions.DIV.Conj
open Formalism.BasicNotions.DV NumberField IsDedekindDomain

theorem Formalism.MainNotions.DIV.Conj.valuation_conj (D : D7) (w : D.what₂.places.Pl) (x : D.what₂.LL) :
    (D.plEq (D.what₂.places.conj w)).valuation D.what₂.LL x = (D.plEq w).valuation D.what₂.LL (star x) := by sorry
