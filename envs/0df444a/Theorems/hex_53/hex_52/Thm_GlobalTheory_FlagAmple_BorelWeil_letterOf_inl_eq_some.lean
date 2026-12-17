-- Prove2me | Theorems.hex_53.hex_52.Thm_GlobalTheory_FlagAmple_BorelWeil_letterOf_inl_eq_some
-- name    : GlobalTheory.FlagAmple.BorelWeil.letterOf_inl_eq_some
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:43:39.853486+00:00
-- url     : https://prove2.me/theorems/5352ea4a-2a82-5c61-a65f-bceb06696e49
-- title:
--   Borel Weil: letter Of inl eq some
-- statement:
--   The Borel Weil construction uses the letter Of inl eq some property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DivisorDecompositionFlagSteps.lean#L120-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DivisorDecompositionFlagSteps.lean#L120-L130

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_f6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetDivZero
import Definitions.hex_9d.hex_03.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_MkTauEmbInjective
import Definitions.hex_27.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DivisorDecompositionFlagSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
noncomputable section
open GlobalTheory GlobalTheory.FlagAmple GlobalTheory.FlagAmple.BorelWeil
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (Dw : Datum H)

theorem GlobalTheory.FlagAmple.BorelWeil.letterOf_inl_eq_some (τ : E →+* ℂ) (k : ℕ) (x : Letter Dw) :
    letterOf Dw (.inl (τ, k)) = some x ↔ τ = x.1 ∧ k = x.2 := by sorry
