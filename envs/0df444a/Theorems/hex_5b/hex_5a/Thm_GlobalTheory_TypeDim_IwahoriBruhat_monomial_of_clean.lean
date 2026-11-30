-- Prove2me | Theorems.hex_5b.hex_5a.Thm_GlobalTheory_TypeDim_IwahoriBruhat_monomial_of_clean
-- name    : GlobalTheory.TypeDim.IwahoriBruhat.monomial_of_clean
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:20:27.962804+00:00
-- url     : https://prove2.me/theorems/5b5af395-a8cf-538d-84dd-2298549fc021
-- title:
--   Iwahori Bruhat: monomial of clean
-- statement:
--   The Iwahori Bruhat construction uses the monomial of clean property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MonomialOfClean.lean#L47-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MonomialOfClean.lean#L47-L75

import Mathlib
import Definitions.hex_68.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvAtParabNeZero
import Definitions.hex_11.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MonomialOfClean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.CuspidalSupportClasses GlobalTheory.TypeDim ValuativeRel
open scoped TensorProduct
open GlobalTheory GlobalTheory.TypeDim GlobalTheory.TypeDim.IwahoriBruhat
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem GlobalTheory.TypeDim.IwahoriBruhat.monomial_of_clean (g : GL (Fin n) k) (h : ∀ i, Clean g.val i) :
    ∃ (w : Equiv.Perm (Fin n)) (c : Fin n → kˣ), g = GlobalTheory.Parabolic.permGL k w * diagT k (Fin n) c := by sorry
