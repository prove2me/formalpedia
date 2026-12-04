-- Prove2me | Theorems.hex_b3.hex_d3.Thm_GlobalTheory_sigR_inclE_adic
-- name    : GlobalTheory.sigR_inclE_adic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:38:32.47336+00:00
-- url     : https://prove2.me/theorems/b3d35d54-1863-5604-8a14-ee6e0b81f46b
-- title:
--   Global Theory: sig R incl E adic
-- statement:
--   The Global Theory construction uses the sig R incl E adic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelActsTriviallyOnDiscriminantGroup.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelActsTriviallyOnDiscriminantGroup.lean#L15-L18

import Mathlib
import Definitions.hex_47.hex_9d.Def_Formalism_LocalToGlobal_HermitianForms_DefsGH
import Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT
import Definitions.hex_a5.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelActsTriviallyOnDiscriminantGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.UG Formalism.L2.Forms Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.sigR_inclE_adic (σ : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F)) (a : E) :
    sigR σ (v.adicCompletion F) (inclE (F := F) (v.adicCompletion F) a) =
      inclE (F := F) (v.adicCompletion F) (σ a) := by sorry
