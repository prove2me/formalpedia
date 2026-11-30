-- Prove2me | Theorems.hex_9a.hex_51.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TwistedTriples_badS_eq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TwistedTriples.badS_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:07:17.342084+00:00
-- url     : https://prove2.me/theorems/9a517eaa-e121-54a8-bbfe-5dcd99a64455
-- title:
--   Twisted Triples: bad S eq
-- statement:
--   The Twisted Triples construction uses the bad S eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/TwistedTriples.lean#L133-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/TwistedTriples.lean#L133-L140

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_76.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TwistedTriples
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TwistedTriples
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
variable (D : D7)

theorem GlobalTheory.IndefiniteRowSideFullHecke.TwistedTriples.badS_eq (a : D.nd.Loc) : badS D a = ↑(D.nd.S a) := by sorry
