-- Prove2me | Theorems.hex_6c.hex_37.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TwistedGLEmbedding_pW_eq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TwistedGLEmbedding.pW_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:07:16.565987+00:00
-- url     : https://prove2.me/theorems/6c373c9e-72dd-5618-94df-ddfda7522a20
-- title:
--   Twisted GLEmbedding: p W eq
-- statement:
--   The Twisted GLEmbedding construction uses the p W eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/TwistedGLEmbedding.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/TwistedGLEmbedding.lean#L47-L48

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_00.hex_87.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistedGLEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TwistedGLEmbedding
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable {R : Ranks} (P : HCParam R) (a : Fin R.m)

theorem GlobalTheory.IndefiniteRowSideFullHecke.TwistedGLEmbedding.pW_eq : pW a = (R.k : ℚ) + a.1 := by sorry
