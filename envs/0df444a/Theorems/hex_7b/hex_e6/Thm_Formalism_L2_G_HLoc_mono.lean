-- Prove2me | Theorems.hex_7b.hex_e6.Thm_Formalism_L2_G_HLoc_mono
-- name    : Formalism.L2.G.HLoc_mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:16:54.287123+00:00
-- url     : https://prove2.me/theorems/7be6ebda-dcf9-55e7-8cae-7b676715242b
-- title:
--   G: HLoc mono
-- statement:
--   The G construction uses the HLoc mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/LamHLocPrinc.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/LamHLocPrinc.lean#L36-L37

import Definitions.hex_24.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_PsiZeroNontrivialCharacter
import Definitions.hex_1c.hex_67.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LamHLocPrinc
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

theorem Formalism.L2.G.HLoc_mono {H H' : Subgroup (GL (Fin N) (resV F v))} (h : H ≤ H') : HLoc F v H ≤ HLoc F v H' := by sorry
