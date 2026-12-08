-- Prove2me | Theorems.hex_6d.hex_34.Thm_GlobalTheory_LocIntw_sphUp_mem
-- name    : GlobalTheory.LocIntw.sphUp_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T00:11:36.093749+00:00
-- url     : https://prove2.me/theorems/6d341e30-2c29-5ef8-a7b5-52e3039f3f01
-- title:
--   Loc Intw: sph Up mem
-- statement:
--   The Loc Intw construction uses the sph Up mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBlockMatrixTwoByTwoFinEq.lean#L500-L501
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBlockMatrixTwoByTwoFinEq.lean#L500-L501

import Mathlib
import Definitions.hex_e3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedHermN
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBlockMatrixTwoByTwoFinEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.LocIntw
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {n : ℕ}
  (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (ν : (R ⊗[F] E)ˣ →* ℝ≥0) (K : Subgroup (HA R σ Q))
variable {R σ Q ν K}
variable [TopologicalSpace R]
variable [IsTopologicalRing R] [FiniteDimensional F E] [T2Space R]

theorem GlobalTheory.LocIntw.sphUp_mem (h : IsIwasawaUp R σ Q ν K) (hν : Continuous ν) (hK : IsCompact (K : Set (HA R σ Q))) (s : ℂ) :
    sphUp R σ Q ν K s ∈ psUp R σ Q ν K 1 s := by sorry
