-- Prove2me | Theorems.hex_97.hex_43.Thm_GlobalTheory_PolArc_exists_jK_eq
-- name    : GlobalTheory.PolArc.exists_jK_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:03:26.054399+00:00
-- url     : https://prove2.me/theorems/9743a2e7-d539-51be-a283-98173e426d3b
-- title:
--   Pol Arc: exists j K eq
-- statement:
--   The Pol Arc construction uses the exists j K eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolynomialArcHolds.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolynomialArcHolds.lean#L23-L25

import Mathlib
import Definitions.hex_d8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntOfIsIntegral
import Definitions.hex_a8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPAdicArcBaseStatement
import Definitions.hex_8c.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcComparisonStatement
import Definitions.hex_22.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcSectionStatement
import Definitions.hex_ac.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcFrameStatement
import Definitions.hex_1e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcValuationStatement
import Definitions.hex_16.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialArcHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
open GlobalTheory GlobalTheory.PolArc

theorem GlobalTheory.PolArc.exists_jK_eq {R : Type} [CommRing R] [IsDomain R] (x : Sp R) (hx : x.asIdeal = ⊥) :
    ∃ z : Sp (FractionRing R), Out.jK R z = x := by sorry
