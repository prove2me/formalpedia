-- Prove2me | Theorems.hex_d8.hex_23.Thm_GlobalTheory_T_root_lines_weight_bound_of_free
-- name    : GlobalTheory.T.root_lines_weight_bound_of_free
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:03:50.946077+00:00
-- url     : https://prove2.me/theorems/d82306c2-9769-55d6-91cf-3ff69e0f6835
-- title:
--   T: root lines weight bound of free
-- statement:
--   The T construction uses the root lines weight bound of free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootLinesWeightBoundOfFreeStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootLinesWeightBoundOfFreeStatement.lean#L9-L10

import Mathlib
import Definitions.hex_1e.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootLinesWeightBoundOfFree
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_18.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootLinesWeightBoundOfFreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.root_lines_weight_bound_of_free : FarguesHodgeTate → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [Fintype (_root_.GlobalTheory.CompanionTheory.Ar.CMType H)] (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (M : Top.RootModel (_root_.GlobalTheory.CompanionTheory.Ar.CMType H) (D.p + D.q)) (𝔐 : HodgeCpt Y S M.y) (Fl : 𝔐.Flag) (e : _root_.GlobalTheory.CompanionTheory.Ar.CMType H × Fin (D.p + D.q) → M.Ω) (p : ℕ), p ∈ S → HTFree 𝔐 p → Fl.RootLines M.xdeg e → ∀ mu : Top.Wt (_root_.GlobalTheory.CompanionTheory.Ar.CMType H) (D.p + D.q), Top.Dominant mu → M.NefAt p mu 0 := by sorry
