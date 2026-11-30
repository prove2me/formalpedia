-- Prove2me | Theorems.hex_cb.hex_a9.Thm_GlobalTheory_CompanionTheory_Relay_sqrt_discriminant_bounds_cm_field
-- name    : GlobalTheory.CompanionTheory.Relay.sqrt_discriminant_bounds_cm_field
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:14:13.723628+00:00
-- url     : https://prove2.me/theorems/cba9f934-0087-5825-8b10-881e14173968
-- title:
--   Relay: sqrt discriminant bounds cm field
-- statement:
--   The Relay construction uses the sqrt discriminant bounds cm field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/SqrtDiscriminantBoundsCmField.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/SqrtDiscriminantBoundsCmField.lean#L8-L9

import Mathlib
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_fa.hex_74.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_SqrtDiscriminantBoundsCmField
import Definitions.hex_57.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SqrtDiscriminantBoundsCmField
import Theorems.hex_32.hex_9b.Thm_PositivityTheory_Xgf_sqrt_discriminant_bounds_cm_field

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
set_option maxHeartbeats 1000000

theorem GlobalTheory.CompanionTheory.Relay.sqrt_discriminant_bounds_cm_field : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E), 1 ≤ Real.sqrt H.d ∧ Real.sqrt H.d ≤ rootDiscr E := by sorry
