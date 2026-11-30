-- Prove2me | Theorems.hex_ce.hex_c5.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_local_diag_matrix_conj_transpose
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.local_diag_matrix_conj_transpose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:10:10.813207+00:00
-- url     : https://prove2.me/theorems/cec5be10-4857-59c1-9d46-e0951850883a
-- title:
--   Local Lattice Bases: local diag matrix conj transpose
-- statement:
--   The Local Lattice Bases construction uses the local diag matrix conj transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/ComplementSmulLocalExtensionMatrix.lean#L200-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/ComplementSmulLocalExtensionMatrix.lean#L200-L207

import Definitions.hex_40.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdelicFunctionRightTranslateDiamond
import Definitions.hex_eb.hex_bb.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ComplementSmulLocalExtensionMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open NumberField IsDedekindDomain Formalism.UG Classical Matrix Formalism.BasicNotions Formalism.L2.Forms
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (σ : E →ₐ[F] E)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.local_diag_matrix_conj_transpose (M : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) :
    cT (sigR σ (FiniteAdeleRing (𝓞 F) F)) (localDiagMatrix v M) = localDiagMatrix v (cT (sigR σ (v.adicCompletion F)) M) := by sorry
