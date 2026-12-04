-- Prove2me | Theorems.hex_d5.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_LieStalk_mem_localizedIn_iff
-- name    : GlobalTheory.CompanionTheory.Ar.LieStalk.mem_localizedIn_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:42:13.047206+00:00
-- url     : https://prove2.me/theorems/d5cfb609-8d6a-5bd6-b114-d2bfcb05ccf5
-- title:
--   Lie Stalk: mem localized In iff
-- statement:
--   The Lie Stalk construction uses the mem localized In iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SemiabelianLieLatticeAgree.lean#L102-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SemiabelianLieLatticeAgree.lean#L102-L134

import Mathlib
import Definitions.hex_96.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecStalkSpecializesComp
import Definitions.hex_71.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianLieLatticeEqStatement
import Definitions.hex_fa.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveStatement
import Definitions.hex_1d.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularLocalRingFractionFieldStatement
import Definitions.hex_ed.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightOnePrimeDvrStalkStatement
import Definitions.hex_ed.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelDescendsBaseChangeStatement
import Definitions.hex_a0.hex_79.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeRangeOfStalkStatement
import Definitions.hex_00.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PLatticesAgree
import Definitions.hex_33.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PHeightOneIntersection
import Definitions.hex_52.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianLieLatticeAgree
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieStalk
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieStalk
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X}

theorem GlobalTheory.CompanionTheory.Ar.LieStalk.mem_localizedIn_iff (h : IsCptGen ξ) (G : Over X) [GrpObj G] [IsCommMonObj G] [Smooth G.hom] {E : Type}
    [AddCommGroup E] [Module Ω E] (M : LieModel G ξ E) {p q : Cpt ξ} (hs : q.1 ⤳ p.1)
    (P : PrimeSpectrum (regAt ξ p)) (hu : ∀ s : regAt ξ p, s ∉ P.asIdeal → (s : Ω)⁻¹ ∈ regAt ξ q)
    (hd : ∀ a ∈ regAt ξ q, ∃ s : regAt ξ p, s ∉ P.asIdeal ∧ (s : Ω) * a ∈ regAt ξ p) (v : E) :
    v ∈ GroundTheory.Heights₂.Heights.Model.localizedIn P.asIdeal (M.lat p) ↔ v ∈ M.lat q := by sorry
