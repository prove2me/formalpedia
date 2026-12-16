-- Prove2me | Theorems.hex_5c.hex_1e.Thm_GlobalTheory_PolFan_mem_balForms_of_smul
-- name    : GlobalTheory.PolFan.mem_balForms_of_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:15:13.187513+00:00
-- url     : https://prove2.me/theorems/5c1e9b36-e82c-5562-bf61-043de1b09896
-- title:
--   Pol Fan: mem bal Forms of smul
-- statement:
--   The Pol Fan construction uses the mem bal Forms of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeMultipleRationalSpan.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeMultipleRationalSpan.lean#L14-L18

import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_86.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeMultipleRationalSpan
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
open GlobalTheory GlobalTheory.PolFan
variable {O : Type} [CommRing O] {bar : O → O} {X : Type} [AddCommGroup X] [Module O X]

theorem GlobalTheory.PolFan.mem_balForms_of_smul {n : ℤ} (hn : n ≠ 0) {β : LinearMap.BilinForm ℤ X} (h : n • β ∈ balForms bar X) :
    β ∈ balForms bar X := by sorry
