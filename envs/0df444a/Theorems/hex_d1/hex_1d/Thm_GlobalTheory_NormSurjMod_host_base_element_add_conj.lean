-- Prove2me | Theorems.hex_d1.hex_1d.Thm_GlobalTheory_NormSurjMod_host_base_element_add_conj
-- name    : GlobalTheory.NormSurjMod.host_base_element_add_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:47:39.118513+00:00
-- url     : https://prove2.me/theorems/d11da711-3c74-4d8c-8646-51a7342ce362
-- title:
--   Norm Surj Mod: host base element add conj
-- statement:
--   The Norm Surj Mod construction uses the host base element add conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormEquationModN.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormEquationModN.lean#L35-L42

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

theorem GlobalTheory.NormSurjMod.host_base_element_add_conj (H : Host E) : H.w0 + H.bar H.w0 = 1 := by sorry
