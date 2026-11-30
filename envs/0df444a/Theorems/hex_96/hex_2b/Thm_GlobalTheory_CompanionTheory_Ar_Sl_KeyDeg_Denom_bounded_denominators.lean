-- Prove2me | Theorems.hex_96.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_Sl_KeyDeg_Denom_bounded_denominators
-- name    : GlobalTheory.CompanionTheory.Ar.Sl.KeyDeg.Denom.bounded_denominators
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:16:17.797138+00:00
-- url     : https://prove2.me/theorems/962bbcca-8970-5e6d-8d58-949a692da657
-- title:
--   Denom: bounded denominators
-- statement:
--   The Denom construction uses the bounded denominators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SectionModuleBoundedDenominator.lean#L122-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SectionModuleBoundedDenominator.lean#L122-L162

import Mathlib
import Definitions.hex_1d.hex_f5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyBadSt
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_e9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LeWchartOne
import Definitions.hex_d1.hex_be.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EqZeroOfSmulEqZero
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_2a.hex_38.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionModuleBoundedDenominator
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.KeyGen GlobalTheory.CompanionTheory.Ar.Sl.KeyDeg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.KeyDeg GlobalTheory.CompanionTheory.Ar.Sl.KeyDeg.Denom
variable {R : Type} [CommRing R] [IsDomain R] {X : Scheme.{0}}

theorem GlobalTheory.CompanionTheory.Ar.Sl.KeyDeg.Denom.bounded_denominators : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (G : Over (Sp R)) [GrpObj G]
    [Smooth G.hom] [GeometricallyConnected G.hom] [QuasiCompact G.hom] (M : LB G.left), M.IsLB →
    ∀ t : SecMod G.hom M, t ≠ 0 → ∃ d₀ : R, d₀ ≠ 0 ∧ ∀ (x d : R) (u : SecMod G.hom M), d ≠ 0 → d • u = x • t →
      d ∣ d₀ * x := by sorry
