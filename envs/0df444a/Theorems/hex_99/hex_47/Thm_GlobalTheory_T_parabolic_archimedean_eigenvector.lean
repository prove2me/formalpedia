-- Prove2me | Theorems.hex_99.hex_47.Thm_GlobalTheory_T_parabolic_archimedean_eigenvector
-- name    : GlobalTheory.T.parabolic_archimedean_eigenvector
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:22:00.663514+00:00
-- url     : https://prove2.me/theorems/99470b90-8090-5a51-8f9a-dfd80d6d960e
-- title:
--   T: parabolic archimedean eigenvector
-- statement:
--   The T construction uses the parabolic archimedean eigenvector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicArchimedeanEigenvectorStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicArchimedeanEigenvectorStatement.lean#L13-L14

import Mathlib
import Definitions.hex_aa.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicArchimedeanEigenvector
import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_f8.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinIsotropicLine_53d38f19ac675ff1
import Definitions.hex_89.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicArchimedeanEigenvectorStatement
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal
open Formalism.UG (cT bc)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.parabolic_archimedean_eigenvector : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (x : Matrix (Fin n) (Fin 1) E) (pL : Matrix (Fin 1) (Fin n) E), pL * x = 1 → ∀ q : GAd σ J, (∀ w : InfinitePlace F, ∃ β : GL (Fin 1) (w.Completion ⊗[F] E), (matHom _ σ J (projArch σ J w q)).1 * x.map (inclR (F := F) w.Completion) = x.map (inclR (F := F) w.Completion) * β.1) → (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F), ∃ β : GL (Fin 1) (Fv F v ⊗[F] E), (matHom _ σ J (proj σ J v q)).1 * x.map (inclR (F := F) (Fv F v)) = x.map (inclR (F := F) (Fv F v)) * β.1) → ∃ l : (AF F ⊗[F] E)ˣ, (matHom _ σ J q).1 * adMat F x = l.1 • adMat F x := by sorry
