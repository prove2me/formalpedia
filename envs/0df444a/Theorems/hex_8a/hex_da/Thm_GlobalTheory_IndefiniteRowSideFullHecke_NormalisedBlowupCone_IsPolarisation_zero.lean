-- Prove2me | Theorems.hex_8a.hex_da.Thm_GlobalTheory_IndefiniteRowSideFullHecke_NormalisedBlowupCone_IsPolarisation_zero
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.NormalisedBlowupCone.IsPolarisation.zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:07:42.904295+00:00
-- url     : https://prove2.me/theorems/8ada5b72-507b-56e9-bc87-03553aa305a5
-- title:
--   Is Polarisation: zero
-- statement:
--   The Is Polarisation construction uses the zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/NormalisedBlowupCone.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/NormalisedBlowupCone.lean#L44-L48

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_0e.hex_2b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_NormalisedBlowupCone
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.NormalisedBlowupCone
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : Host E}

theorem GlobalTheory.IndefiniteRowSideFullHecke.NormalisedBlowupCone.IsPolarisation.zero {q : ℕ} {ψ : ConeFn H} (h : IsPolarisation q ψ) {X : Type} [AddCommGroup X]
    [Module (𝓞 E) X] (hX : IsCuspLattice E q X) {β : PosForm H X} (e : β.1 = 0) : ψ X β = 0 := by sorry
