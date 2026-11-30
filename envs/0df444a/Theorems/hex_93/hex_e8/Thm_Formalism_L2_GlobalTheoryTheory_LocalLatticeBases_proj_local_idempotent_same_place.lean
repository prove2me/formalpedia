-- Prove2me | Theorems.hex_93.hex_e8.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_proj_local_idempotent_same_place
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.proj_local_idempotent_same_place
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:27:47.959132+00:00
-- url     : https://prove2.me/theorems/93e8e633-d034-5ab3-a313-f619e0f3b143
-- title:
--   Local Lattice Bases: proj local idempotent same place
-- statement:
--   The Local Lattice Bases construction uses the proj local idempotent same place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/ComplementSmulLocalExtensionMatrix.lean#L170-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/ComplementSmulLocalExtensionMatrix.lean#L170-L170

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.proj_local_idempotent_same_place : prV (E := E) v (localIdempotent (E := E) v) = 1 := by sorry
