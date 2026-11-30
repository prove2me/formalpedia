-- Prove2me | Theorems.hex_4b.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_GMove_eta_comp
-- name    : GlobalTheory.CompanionTheory.Ar.GMove.eta_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:40:45.041333+00:00
-- url     : https://prove2.me/theorems/4b50db23-6189-518e-bffd-2cfc39813719
-- title:
--   GMove: eta comp
-- statement:
--   The GMove construction uses the eta comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelBaseChangeIsoCompat.lean#L49-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelBaseChangeIsoCompat.lean#L49-L62

import Mathlib
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_b3.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductPullbackIffStatement
import Definitions.hex_51.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeIsoCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open MonoidalCategory CartesianMonoidalCategory MonObj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GMove
variable {X X' : Scheme.{0}} {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.GMove.eta_comp {G : Over X} [GrpObj G] {G' : Over X'} [GrpObj G'] (f : X' ⟶ X) (φ : G'.left ⟶ G.left)
    (h : IsGrpPullback G' G f φ) : η[G'].left ≫ φ = f ≫ η[G].left := by sorry
