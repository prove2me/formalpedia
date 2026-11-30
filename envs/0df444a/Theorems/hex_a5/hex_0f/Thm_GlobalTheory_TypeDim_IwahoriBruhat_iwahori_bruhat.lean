-- Prove2me | Theorems.hex_a5.hex_0f.Thm_GlobalTheory_TypeDim_IwahoriBruhat_iwahori_bruhat
-- name    : GlobalTheory.TypeDim.IwahoriBruhat.iwahori_bruhat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:20:29.772201+00:00
-- url     : https://prove2.me/theorems/a50f72cc-0291-51ef-ab7f-1e1d69b36408
-- title:
--   Iwahori Bruhat: iwahori bruhat
-- statement:
--   The Iwahori Bruhat construction uses the iwahori bruhat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MonomialOfClean.lean#L347-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MonomialOfClean.lean#L347-L351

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

theorem GlobalTheory.TypeDim.IwahoriBruhat.iwahori_bruhat : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : ℕ) (g : GL (Fin n) k), ∃ (j j' : unipLevel k n) (w : Equiv.Perm (Fin n)) (c : Fin n → kˣ),
      g = incl k n j * (GlobalTheory.Parabolic.permGL k w * diagT k (Fin n) c) * incl k n j' := by sorry
