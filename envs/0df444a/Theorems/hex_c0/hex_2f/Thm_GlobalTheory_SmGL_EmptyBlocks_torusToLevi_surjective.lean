-- Prove2me | Theorems.hex_c0.hex_2f.Thm_GlobalTheory_SmGL_EmptyBlocks_torusToLevi_surjective
-- name    : GlobalTheory.SmGL.EmptyBlocks.torusToLevi_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:26:02.299009+00:00
-- url     : https://prove2.me/theorems/c02fecd0-294f-5c0e-9db1-2b069e3e1335
-- title:
--   Empty Blocks: torus To Levi surjective
-- statement:
--   The Empty Blocks construction uses the torus To Levi surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JordanHolderMultiplicityJacquetEqBorelJacquetOfS.lean#L79-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JordanHolderMultiplicityJacquetEqBorelJacquetOfS.lean#L79-L90

import Mathlib
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityJacquetEqBorelJacquetOfS
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
variable (R : Type) [CommRing R] {β n : Type} [Fintype β] [LinearOrder β] [Fintype n] [DecidableEq n]
  {c : β → Type} [∀ j, Fintype (c j)] [∀ j, DecidableEq (c j)] (f : (Σ j, c j) ≃ n)

theorem GlobalTheory.SmGL.EmptyBlocks.torusToLevi_surjective (hf : Function.Injective (blk f)) :
    Function.Surjective (torusToLevi R f) := by sorry
