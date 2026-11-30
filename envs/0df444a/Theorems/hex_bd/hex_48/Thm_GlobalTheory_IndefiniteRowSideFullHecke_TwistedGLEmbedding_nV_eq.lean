-- Prove2me | Theorems.hex_bd.hex_48.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TwistedGLEmbedding_nV_eq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TwistedGLEmbedding.nV_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:07:17.296496+00:00
-- url     : https://prove2.me/theorems/bd48e0c6-371a-516b-9fac-54ae7ff3b7bf
-- title:
--   Twisted GLEmbedding: n V eq
-- statement:
--   The Twisted GLEmbedding construction uses the n V eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/TwistedGLEmbedding.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/TwistedGLEmbedding.lean#L57-L61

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.TwistedGLEmbedding.nV_eq (R : Ranks) : (R.nV : ℚ) = (R.k : ℚ) + R.m - 1 + R.t := by sorry
