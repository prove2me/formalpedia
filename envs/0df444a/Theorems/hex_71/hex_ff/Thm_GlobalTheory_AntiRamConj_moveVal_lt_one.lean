-- Prove2me | Theorems.hex_71.hex_ff.Thm_GlobalTheory_AntiRamConj_moveVal_lt_one
-- name    : GlobalTheory.AntiRamConj.moveVal_lt_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T17:48:37.60417+00:00
-- url     : https://prove2.me/theorems/71ffce88-e9ec-59f2-893e-80bdfb4e24f7
-- title:
--   Anti Ram Conj: move Val lt one
-- statement:
--   The Anti Ram Conj construction uses the move Val lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CcSymmAlgebraMapHost.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CcSymmAlgebraMapHost.lean#L18-L21

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CcSymmAlgebraMapHost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped Pointwise
open GlobalTheory GlobalTheory.AntiRamConj
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]

theorem GlobalTheory.AntiRamConj.moveVal_lt_one (c : Ω ≃+* Ω) (B : ValuationSubring Ω) (y : Ω) :
    (moveVal c B).valuation y < 1 ↔ B.valuation (c.symm y) < 1 := by sorry
