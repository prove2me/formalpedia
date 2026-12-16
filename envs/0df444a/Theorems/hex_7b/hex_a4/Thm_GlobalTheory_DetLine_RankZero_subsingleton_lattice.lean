-- Prove2me | Theorems.hex_7b.hex_a4.Thm_GlobalTheory_DetLine_RankZero_subsingleton_lattice
-- name    : GlobalTheory.DetLine.RankZero.subsingleton_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:19:13.099364+00:00
-- url     : https://prove2.me/theorems/7ba42c20-15e7-575f-bb2f-e5cb5b478d4a
-- title:
--   Rank Zero: subsingleton lattice
-- statement:
--   The Rank Zero construction uses the subsingleton lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasMarkingPreservingTransportOfRankZero.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasMarkingPreservingTransportOfRankZero.lean#L30-L37

import Mathlib
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSectionOfChg
import Definitions.hex_0e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasMarkingPreservingTransportOfRankZero
import Theorems.hex_df.hex_d0.Thm_GlobalTheory_CosetGood_subsingleton_lattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HermitianCompactForm GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.DetLine
open GlobalTheory GlobalTheory.DetLine GlobalTheory.DetLine.RankZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}

theorem GlobalTheory.DetLine.RankZero.subsingleton_lattice (D : Datum H) (hD : D.p + D.q = 0) : Subsingleton D.La := by sorry
