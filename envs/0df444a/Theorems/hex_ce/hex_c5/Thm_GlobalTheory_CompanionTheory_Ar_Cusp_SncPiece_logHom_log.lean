-- Prove2me | Theorems.hex_ce.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SncPiece_logHom_log
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.SncPiece.logHom_log
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:39:41.402589+00:00
-- url     : https://prove2.me/theorems/cec5b119-ddb5-538b-8afd-14c156652b2f
-- title:
--   Snc Piece: log Hom log
-- statement:
--   The Snc Piece construction uses the log Hom log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/PotentialsBoundedRegSettingEqReference.lean#L148-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/PotentialsBoundedRegSettingEqReference.lean#L148-L154

import Mathlib
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open AlgebraicGeometry CategoryTheory MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.Regular (PotentialCharts)
open ReciprocityTheory.AnForm.M (LocPot)
open GlobalTheory.CompanionTheory.Ar.Cusp.SncPiece
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  (D : ComponentData II Ψ K J Ω W)

theorem GlobalTheory.CompanionTheory.Ar.Cusp.SncPiece.logHom_log (A : HermLine J) : LogHom D A.a fun z => Real.log (A.h z) := by sorry
