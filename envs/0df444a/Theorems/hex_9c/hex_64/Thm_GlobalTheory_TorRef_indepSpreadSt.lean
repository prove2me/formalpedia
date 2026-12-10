-- Prove2me | Theorems.hex_9c.hex_64.Thm_GlobalTheory_TorRef_indepSpreadSt
-- name    : GlobalTheory.TorRef.indepSpreadSt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T05:38:02.390375+00:00
-- url     : https://prove2.me/theorems/9c64e2d2-4f10-5082-a9ee-a2dae36c7701
-- title:
--   Tor Ref: indep Spread St
-- statement:
--   The Tor Ref construction uses the indep Spread St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IndependentSpreadHolds.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IndependentSpreadHolds.lean#L18-L27

import Mathlib
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_41.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndependenceFieldExtensionStatement
import Definitions.hex_d2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndependenceGenericOfSpecialStatement
import Definitions.hex_b1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndependentSpreadHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LN GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.TorRef

theorem GlobalTheory.TorRef.indepSpreadSt : IndepSpreadSt := by sorry
