-- Prove2me | Theorems.hex_5c.hex_ef.Thm_Formalism_L2_G_JLoc_eq_HLoc
-- name    : Formalism.L2.G.JLoc_eq_HLoc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:33:41.617975+00:00
-- url     : https://prove2.me/theorems/5cef49ab-6eaf-5d19-b9fc-2e4e24476c3a
-- title:
--   G: JLoc eq HLoc
-- statement:
--   The G construction uses the JLoc eq HLoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/LamHLocPrinc.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/LamHLocPrinc.lean#L39-L40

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

theorem Formalism.L2.G.JLoc_eq_HLoc (a t : ℕ) (fixLast : Bool) (fc : ℕ) :
    JLoc F v N a t fixLast fc = HLoc F v (JBar (resV F v) N a t fixLast fc) := by sorry
