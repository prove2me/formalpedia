-- Prove2me | Theorems.hex_d9.hex_51.Thm_Formalism_L2_G_HLoc_le_range
-- name    : Formalism.L2.G.HLoc_le_range
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:33:41.4302+00:00
-- url     : https://prove2.me/theorems/d95189a0-7dab-5da2-a851-1a21eea98b3f
-- title:
--   G: HLoc le range
-- statement:
--   The G construction uses the HLoc le range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/LamHLocPrinc.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/LamHLocPrinc.lean#L26-L29

import Definitions.hex_24.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_PsiZeroNontrivialCharacter
import Definitions.hex_1c.hex_67.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LamHLocPrinc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {N : ℕ}

theorem Formalism.L2.G.HLoc_le_range (H : Subgroup (GL (Fin N) (resV F v))) :
    HLoc F v H ≤ (bc (n := Fin N) (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F))).range := by sorry
