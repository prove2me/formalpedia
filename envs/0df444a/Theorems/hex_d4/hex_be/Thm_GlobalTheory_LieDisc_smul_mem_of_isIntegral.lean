-- Prove2me | Theorems.hex_d4.hex_be.Thm_GlobalTheory_LieDisc_smul_mem_of_isIntegral
-- name    : GlobalTheory.LieDisc.smul_mem_of_isIntegral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:44:20.552347+00:00
-- url     : https://prove2.me/theorems/d4be8d03-a14d-41f7-84b4-3c8f679745ae
-- title:
--   Lie Disc: smul mem of is Integral
-- statement:
--   The Lie Disc construction uses the smul mem of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulMemOfIsIntegral.lean#L79-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulMemOfIsIntegral.lean#L79-L85

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieDisc
open NumberField Matrix GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.LieDisc.smul_mem_of_isIntegral {Λ : Submodule (𝓞 E) (Fin r → E)} {c : E} (hc : IsIntegral ℤ c)
    {x : Fin r → E} (hx : x ∈ Λ) : c • x ∈ Λ := by sorry
