-- Prove2me | Theorems.hex_98.hex_9b.Thm_GlobalTheory_CompanionTheory_IntCoord_coords_integral_iff
-- name    : GlobalTheory.CompanionTheory.IntCoord.coords_integral_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:36:05.313703+00:00
-- url     : https://prove2.me/theorems/989be92b-a28d-542c-867f-40db839f6d96
-- title:
--   Int Coord: coords integral iff
-- statement:
--   The Int Coord construction uses the coords integral iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralBasisLocalIntegrality.lean#L135-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralBasisLocalIntegrality.lean#L135-L169

import Mathlib
import Definitions.hex_7b.hex_f0.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_GENSL
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarchProps
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_db.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralBasisLocalIntegrality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3.R (G2 Jd md KA LInv pri dia2 pt)
open scoped NumberField.AdeleRing ValuativeRel ComplexConjugate
open GroundTheory.Global.AdicLiesOver
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IntCoord
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.IntCoord.coords_integral_iff : ∀ (K : Type) [Field K] [NumberField K] (v : Pl) (β : Module.Basis (Fin 2) ℚ K), IntB β → ∀ x : Fin 2 → Qv v, (∀ (w : PlK K) [w.asIdeal.LiesOver v.asIdeal], (∑ i, x i • algebraMap K (Kv K w) (β i)) ∈ 𝒪[Kv K w]) ↔ ∀ i, x i ∈ 𝒪[Qv v] := by sorry
