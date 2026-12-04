-- Prove2me | Theorems.hex_7d.hex_c4.Thm_GlobalTheory_SSRank_ssRankUnique_holds
-- name    : GlobalTheory.SSRank.ssRankUnique_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:18:34.387508+00:00
-- url     : https://prove2.me/theorems/7dc4cdce-7a22-56e7-b442-76f5beab5652
-- title:
--   SSRank: ss Rank Unique holds
-- statement:
--   The SSRank construction uses the ss Rank Unique holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L371-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L371-L377

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SSRank
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial
attribute [instance] FRep.acg FRep.mod FRep.fd

theorem GlobalTheory.SSRank.ssRankUnique_holds : GlobalTheory.StringRepresentationDecomposition.SSRankUnique := by sorry
