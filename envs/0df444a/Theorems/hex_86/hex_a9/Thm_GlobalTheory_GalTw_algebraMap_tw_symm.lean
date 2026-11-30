-- Prove2me | Theorems.hex_86.hex_a9.Thm_GlobalTheory_GalTw_algebraMap_tw_symm
-- name    : GlobalTheory.GalTw.algebraMap_tw_symm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:55:42.275122+00:00
-- url     : https://prove2.me/theorems/86a9e822-b02f-58c5-8d1f-77cffda8d096
-- title:
--   Gal Tw: algebra Map tw symm
-- statement:
--   The Gal Tw construction uses the algebra Map tw symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ShortSeriesValueTwistedEqConjugateValue.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ShortSeriesValueTwistedEqConjugateValue.lean#L31-L34

import Mathlib
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_b1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_XLaterHarmonicNotMemSpan
import Definitions.hex_47.hex_09.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsNabTwist
import Definitions.hex_06.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortSeriesValueTwistedEqConjugateValue
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GalTw
open GlobalTheory GlobalTheory.GalTw

theorem GlobalTheory.GalTw.algebraMap_tw_symm {K : Type} [Field K] (ta : K ≃+* K) (S : Type) [CommRing S] [Algebra K S] (x : K) :
    (algebraMap K (Tw ta.symm S) (ta x)).val = algebraMap K S x := by sorry
