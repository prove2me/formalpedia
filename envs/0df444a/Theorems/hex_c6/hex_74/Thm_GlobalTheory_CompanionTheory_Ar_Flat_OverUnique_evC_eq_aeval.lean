-- Prove2me | Theorems.hex_c6.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OverUnique_evC_eq_aeval
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.OverUnique.evC_eq_aeval
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:20:37.451589+00:00
-- url     : https://prove2.me/theorems/c67473f2-13f1-43c4-8dbf-32511454eb60
-- title:
--   Over Unique: ev C eq aeval
-- statement:
--   The Over Unique construction uses the ev C eq aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ComplexPointExistsUniqueEmbedding.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ComplexPointExistsUniqueEmbedding.lean#L19-L21

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Definitions.hex_42.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointExistsUniqueEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo
open GlobalTheory.CompanionTheory.Ar.Flat.OverUnique
open GroundTheory.Heights₂.Heights.LowerBoundFree
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.Ar.Flat.OverUnique.evC_eq_aeval (z : (Σ k, ι k) → ℂ) (g : MRing ι) : evC z g = aeval z g := by sorry
