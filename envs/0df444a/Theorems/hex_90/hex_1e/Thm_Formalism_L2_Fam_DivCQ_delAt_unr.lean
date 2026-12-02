-- Prove2me | Theorems.hex_90.hex_1e.Thm_Formalism_L2_Fam_DivCQ_delAt_unr
-- name    : Formalism.L2.Fam.DivCQ.delAt_unr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:13:04.18792+00:00
-- url     : https://prove2.me/theorems/901eaee9-d835-561c-8a9f-df5ab4bf078b
-- title:
--   Div CQ: del At unr
-- statement:
--   The Div CQ construction uses the del At unr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/RamifiedPrimesTrivialTuple.lean#L63-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/RamifiedPrimesTrivialTuple.lean#L63-L71

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_UnitaryNorms_UnrAEPf
import Definitions.hex_29.hex_8e.Def_Formalism_LocalToGlobal_NumberFieldFamilies_RamifiedPrimesTrivialTuple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.DivCQ
open Formalism.BasicNotions Formalism.L2.Host
variable {D : D7} {C : CharFrame D} {nch : NChoice D}

theorem Formalism.L2.Fam.DivCQ.delAt_unr (l : ℕ) (hl : l.Prime) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : OverP D.host l w) :
    (C.delAt l).UnrAt w := by sorry
