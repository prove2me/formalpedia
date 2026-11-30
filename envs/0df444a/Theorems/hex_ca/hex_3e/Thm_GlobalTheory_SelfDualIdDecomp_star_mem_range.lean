-- Prove2me | Theorems.hex_ca.hex_3e.Thm_GlobalTheory_SelfDualIdDecomp_star_mem_range
-- name    : GlobalTheory.SelfDualIdDecomp.star_mem_range
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:50:18.666215+00:00
-- url     : https://prove2.me/theorems/ca3e4d87-dcea-5378-a39c-f05a1a38c08c
-- title:
--   Self Dual Id Decomp: star mem range
-- statement:
--   The Self Dual Id Decomp construction uses the star mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SelfDualLatticeResolutionOfIdentity.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SelfDualLatticeResolutionOfIdentity.lean#L10-L13

import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCommonDenominator
import Definitions.hex_29.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualLatticeResolutionOfIdentity
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SelfDualIdDecomp
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.SelfDualIdDecomp.star_mem_range (a : 𝓞 E) : star (a : E) ∈ (algebraMap (𝓞 E) E).range := by sorry
