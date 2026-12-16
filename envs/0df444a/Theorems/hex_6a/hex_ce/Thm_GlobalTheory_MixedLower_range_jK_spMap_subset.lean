-- Prove2me | Theorems.hex_6a.hex_ce.Thm_GlobalTheory_MixedLower_range_jK_spMap_subset
-- name    : GlobalTheory.MixedLower.range_jK_spMap_subset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:12:27.721579+00:00
-- url     : https://prove2.me/theorems/6acea35a-79be-5adc-96cf-2b8f64bb6aea
-- title:
--   Mixed Lower: range j K sp Map subset
-- statement:
--   The Mixed Lower construction uses the range j K sp Map subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlowupDivisorLineBundleTrivial.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlowupDivisorLineBundleTrivial.lean#L27-L36

import Mathlib
import Definitions.hex_dd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartMem
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_24.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcPhiDivisor
import Definitions.hex_4a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrExtensionClosedPointStatement
import Definitions.hex_6a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrPointBoundaryCompatibleStatement
import Definitions.hex_dc.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupDivisorLineBundleTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.MixedLower

theorem GlobalTheory.MixedLower.range_jK_spMap_subset {W V : Type} [CommRing W] [IsDomain W] [CommRing V] [IsDomain V] (f : W →+* V)
    (hf : Function.Injective f) : Set.range (jK V ≫ spMap f) ⊆ Set.range (jK W) := by sorry
