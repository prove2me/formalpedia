-- Prove2me | Theorems.hex_6f.hex_96.Thm_GlobalTheory_T_matrix_fixes_lowRankProjector_of_fixes_rationalKernel
-- name    : GlobalTheory.T.matrix_fixes_lowRankProjector_of_fixes_rationalKernel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:38:55.546392+00:00
-- url     : https://prove2.me/theorems/6f9601d5-9b24-57cb-ae96-f334508dd3c8
-- title:
--   T: matrix fixes low Rank Projector of fixes rational Kernel
-- statement:
--   The T construction uses the matrix fixes low Rank Projector of fixes rational Kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixFixesLowRankProjectorOfFixesRationalKernelStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixFixesLowRankProjectorOfFixesRationalKernelStatement.lean#L8-L9

import Mathlib
import Definitions.hex_c9.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixFixesLowRankProjectorOfFixesRationalKernel
import Mathlib
import Definitions.hex_71.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbUnitary
import Definitions.hex_10.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixFixesLowRankProjectorOfFixesRationalKernelStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.QSA GlobalTheory.PlaneSU
open scoped TensorProduct Quaternion
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.matrix_fixes_lowRankProjector_of_fixes_rationalKernel : ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] (M : ℕ) (A₀ : Matrix (Fin M) (Fin 2) E) (B₀ : Matrix (Fin 2) (Fin M) E), B₀ * A₀ = 1 → ∀ G : Matrix (Fin M) (Fin M) (R ⊗[F] E), (∀ v : Fin M → E, B₀.mulVec v = 0 → G.mulVec (fun i => inclR (F := F) R (v i)) = fun i => inclR (F := F) R (v i)) → G * (1 - A₀.map (inclR (F := F) R) * B₀.map (inclR (F := F) R)) = 1 - A₀.map (inclR (F := F) R) * B₀.map (inclR (F := F) R) := by sorry
