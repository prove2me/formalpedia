-- Prove2me | Theorems.hex_bf.hex_94.Thm_GlobalTheory_HorizProof_horizSt
-- name    : GlobalTheory.HorizProof.horizSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:02:00.975758+00:00
-- url     : https://prove2.me/theorems/bf94f933-c755-5ac1-bcbd-877cca3d6725
-- title:
--   Horiz Proof: horiz St
-- statement:
--   The Horiz Proof construction uses the horiz St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HorizontalHolds.lean#L25-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HorizontalHolds.lean#L25-L60

import Mathlib
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_a4.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrArcOutsideAbelianLocusStatement
import Definitions.hex_d0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrArcExtensionUniqueStatement
import Definitions.hex_5e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrArcExtensionOfMonoStatement
import Definitions.hex_2f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArcDataClosedPointStatement
import Definitions.hex_af.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.TorRef
open GlobalTheory GlobalTheory.HorizProof

theorem GlobalTheory.HorizProof.horizSt : HorizSt := by sorry
