-- Prove2me | Theorems.hex_9b.hex_6a.Thm_GlobalTheory_NormSurjMod_host_bar_rt
-- name    : GlobalTheory.NormSurjMod.host_bar_rt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:46:20.304278+00:00
-- url     : https://prove2.me/theorems/9b6ada8a-69f0-41d0-9a45-07ff85d6ae1f
-- title:
--   Norm Surj Mod: host bar rt
-- statement:
--   The Norm Surj Mod construction uses the host bar rt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormEquationModN.lean#L16-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormEquationModN.lean#L16-L33

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_4f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOntoOfLeRadical
import Definitions.hex_41.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEquationModN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.NormSurjMod
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.NormSurjMod.host_bar_rt (H : Host E) : H.bar H.rt = -H.rt := by sorry
