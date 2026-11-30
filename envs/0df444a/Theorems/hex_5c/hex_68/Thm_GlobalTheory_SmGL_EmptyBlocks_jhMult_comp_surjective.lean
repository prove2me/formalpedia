-- Prove2me | Theorems.hex_5c.hex_68.Thm_GlobalTheory_SmGL_EmptyBlocks_jhMult_comp_surjective
-- name    : GlobalTheory.SmGL.EmptyBlocks.jhMult_comp_surjective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:24:54.297312+00:00
-- url     : https://prove2.me/theorems/5c68fccd-f66f-5275-aa66-408948e62b71
-- title:
--   Empty Blocks: jh Mult comp surjective
-- statement:
--   The Empty Blocks construction uses the jh Mult comp surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JordanHolderMultiplicityJacquetEqBorelJacquetOfS.lean#L15-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JordanHolderMultiplicityJacquetEqBorelJacquetOfS.lean#L15-L35

import Mathlib
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityJacquetEqBorelJacquetOfS
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.Exponents ValuativeRel Matrix
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.EmptyBlocks
variable {F G H V W : Type} [Field F] [Group G] [Group H] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

theorem GlobalTheory.SmGL.EmptyBlocks.jhMult_comp_surjective (φ : H →* G) (hφ : Function.Surjective φ) (σ : Representation F G W)
    (ρ : Representation F G V) :
    jhMult (σ.comp φ : Representation F H W) (ρ.comp φ : Representation F H V) = jhMult σ ρ := by sorry
