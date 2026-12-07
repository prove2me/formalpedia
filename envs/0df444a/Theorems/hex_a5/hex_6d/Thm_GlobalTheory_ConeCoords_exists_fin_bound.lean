-- Prove2me | Theorems.hex_a5.hex_6d.Thm_GlobalTheory_ConeCoords_exists_fin_bound
-- name    : GlobalTheory.ConeCoords.exists_fin_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:57:33.479152+00:00
-- url     : https://prove2.me/theorems/a56dd7c5-2727-525d-ac29-4a437c99b56c
-- title:
--   Cone Coords: exists fin bound
-- statement:
--   The Cone Coords construction uses the exists fin bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriplePairPeriodIdentityCaseATwo.lean#L18-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriplePairPeriodIdentityCaseATwo.lean#L18-L49

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_a9.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealScalarArchimedeanAdeleSmulMatrixRealPlace
import Definitions.hex_5b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriplePairPeriodIdentityCaseATwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeCoords
open GlobalTheory.ArchUniq GlobalTheory.ArchUniq.Coord

theorem GlobalTheory.ConeCoords.exists_fin_bound {Z ι : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (S : Submodule ℝ Z) (φ : ι → Z →ₗ[ℝ] ℝ) (h : ∀ z ∈ S, (∀ i, φ i z = 0) → z = 0) :
    ∃ (m : ℕ) (y : Fin m → ι) (K : ℝ), 0 ≤ K ∧ ∀ z ∈ S, ‖z‖ ≤ K * ∑ j, |φ (y j) z| := by sorry
