-- Prove2me | Theorems.hex_78.hex_da.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DeterminantHeightFlags_mem_parFlag_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.DeterminantHeightFlags.mem_parFlag_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:15:40.249238+00:00
-- url     : https://prove2.me/theorems/78da939a-bf99-5343-a874-82771a4b9c67
-- title:
--   Determinant Height Flags: mem par Flag iff
-- statement:
--   The Determinant Height Flags construction uses the mem par Flag iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelEisenstein/DeterminantHeightFlags.lean#L26-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelEisenstein/DeterminantHeightFlags.lean#L26-L44

import Mathlib
import Definitions.hex_f8.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinIsotropicLine_53d38f19ac675ff1
import Definitions.hex_6f.hex_d0.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_DeterminantHeightFlags
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DeterminantHeightFlags
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {j : ℕ}
omit [NumberField E]

theorem GlobalTheory.IndefiniteRowSideFullHecke.DeterminantHeightFlags.mem_parFlag_iff {C : Matrix (Fin n) (Fin j) E} {D : Matrix (Fin j) (Fin n) E} (hD : D * C = 1) (p : GAd σ J) :
    p ∈ parFlag σ J C (fun _ => 0) ↔
      ∃ B : GL (Fin j) (AF F ⊗[F] E), (matHom _ σ J p).1 * adMat F C = adMat F C * B.1 := by sorry
