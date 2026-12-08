-- Prove2me | Theorems.hex_68.hex_ba.Thm_GlobalTheory_LocIntw_mem_siegelParabolic_iff_lowerLeft_eq_zero
-- name    : GlobalTheory.LocIntw.mem_siegelParabolic_iff_lowerLeft_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:26:18.17322+00:00
-- url     : https://prove2.me/theorems/68babdab-25d9-54b5-ac1a-742be658164e
-- title:
--   Loc Intw: mem siegel Parabolic iff lower Left eq zero
-- statement:
--   The Loc Intw construction uses the mem siegel Parabolic iff lower Left eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBlockMatrixTwoByTwoFinEq.lean#L298-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBlockMatrixTwoByTwoFinEq.lean#L298-L307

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
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R] {σ : E →ₐ[F] E} {n : ℕ}
  {Q : Matrix (Fin (n + n)) (Fin (n + n)) E}

theorem GlobalTheory.LocIntw.mem_siegelParabolic_iff_lowerLeft_eq_zero (hQ : Q = StdUnn.blk4 0 1 (-1) 0) {g : HA R σ Q} : g ∈ upperParabolic R σ Q ↔
    ∀ i j : Fin n, matR R σ g (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inl j)) = 0 := by sorry
