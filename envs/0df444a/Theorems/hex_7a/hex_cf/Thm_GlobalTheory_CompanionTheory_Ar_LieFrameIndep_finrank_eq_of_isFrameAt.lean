-- Prove2me | Theorems.hex_7a.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_LieFrameIndep_finrank_eq_of_isFrameAt
-- name    : GlobalTheory.CompanionTheory.Ar.LieFrameIndep.finrank_eq_of_isFrameAt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:15:25.892552+00:00
-- url     : https://prove2.me/theorems/7acf2e70-bd5a-5453-8983-d7bd812ca163
-- title:
--   Lie Frame Indep: finrank eq of is Frame At
-- statement:
--   The Lie Frame Indep construction uses the finrank eq of is Frame At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeFrameSpecializes.lean#L99-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeFrameSpecializes.lean#L99-L127

import Mathlib
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_74.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeFrameSpecializes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar Filter Topology Metric
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieFrameIndep
open GlobalTheory.CompanionTheory.Ar.LieVB

theorem GlobalTheory.CompanionTheory.Ar.LieFrameIndep.finrank_eq_of_isFrameAt {X : Scheme.{0}} {G : Over X} [GrpObj G] [IsCommMonObj G] [Smooth G.hom] {Ω : Type}
    [Field Ω] {ξ : Sp Ω ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E] (M : LieModel G ξ E) {C : Type} [Field C]
    {z : Sp C ⟶ X} (h : genPt ξ ⤳ centre z) {EC : Type} [AddCommGroup EC] [Module C EC] (N : LieModel G z EC)
    {g : ℕ} (b : Fin g → E) (hξ : IsCptGen ξ) (hb : M.lat.IsFrameAt b ⟨centre z, h⟩) :
    Module.finrank C EC = g := by sorry
