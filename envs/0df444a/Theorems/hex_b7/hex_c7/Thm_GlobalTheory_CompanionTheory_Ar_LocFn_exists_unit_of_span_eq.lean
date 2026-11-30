-- Prove2me | Theorems.hex_b7.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_exists_unit_of_span_eq
-- name    : GlobalTheory.CompanionTheory.Ar.LocFn.exists_unit_of_span_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:18:46.66286+00:00
-- url     : https://prove2.me/theorems/b7c7a202-905c-5a5b-90b9-22e4e588722d
-- title:
--   Loc Fn: exists unit of span eq
-- statement:
--   The Loc Fn construction uses the exists unit of span eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExteriorCoeffRatioRegular.lean#L22-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExteriorCoeffRatioRegular.lean#L22-L35

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_d3.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeEqSpanOfIsFrameAt
import Definitions.hex_7d.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExteriorCoeffRatioRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFn

theorem GlobalTheory.CompanionTheory.Ar.LocFn.exists_unit_of_span_eq {Ω W : Type} [Field Ω] [AddCommGroup W] [Module Ω W] (R : Subring Ω) {c m : W}
    (hm : m ≠ 0) (h : Submodule.span R {c} = Submodule.span R {m}) :
    ∃ u : Ω, u ≠ 0 ∧ u ∈ R ∧ u⁻¹ ∈ R ∧ c = u • m := by sorry
