-- Prove2me | Theorems.hex_c2.hex_ae.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_proj_local_extension_same_place
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.proj_local_extension_same_place
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:38:47.943399+00:00
-- url     : https://prove2.me/theorems/c2aedfa2-43ee-530b-966d-8f3fb7b90531
-- title:
--   S0: proj local extension same place
-- statement:
--   The S0 construction uses the proj local extension same place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/ComplementSmulLocalExtensionMatrix.lean#L54-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/ComplementSmulLocalExtensionMatrix.lean#L54-L63

import Definitions.hex_ad.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_AdelicFunctionRightTranslateDiamond
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_36.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_ComplementSmulLocalExtensionMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open NumberField IsDedekindDomain Formalism.UG Classical Matrix Formalism.BasicNotions Formalism.L2.Forms
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.proj_local_extension_same_place (v : HeightOneSpectrum (𝓞 F)) (t : E ⊗[F] v.adicCompletion F) :
    prV (E := E) v (localExtensionTensor v t) = t := by sorry
