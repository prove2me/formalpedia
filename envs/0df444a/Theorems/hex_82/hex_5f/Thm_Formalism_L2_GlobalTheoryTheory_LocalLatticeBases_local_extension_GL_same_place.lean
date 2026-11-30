-- Prove2me | Theorems.hex_82.hex_5f.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_local_extension_GL_same_place
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.local_extension_GL_same_place
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:10:09.986804+00:00
-- url     : https://prove2.me/theorems/825f27db-07cd-5a87-838a-7c6610946e62
-- title:
--   Local Lattice Bases: local extension GL same place
-- statement:
--   The Local Lattice Bases construction uses the local extension GL same place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/ComplementSmulLocalExtensionMatrix.lean#L174-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/ComplementSmulLocalExtensionMatrix.lean#L174-L180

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
variable {n : ℕ} (v : HeightOneSpectrum (𝓞 F))

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.local_extension_GL_same_place (M : GL (Fin n) (E ⊗[F] v.adicCompletion F)) : bc (prV (E := E) v) (localExtensionGL v M) = M := by sorry
