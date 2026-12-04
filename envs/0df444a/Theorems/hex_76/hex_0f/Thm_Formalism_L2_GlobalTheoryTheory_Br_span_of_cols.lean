-- Prove2me | Theorems.hex_76.hex_0f.Thm_Formalism_L2_GlobalTheoryTheory_Br_span_of_cols
-- name    : Formalism.L2.GlobalTheoryTheory.Br.span_of_cols
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:54:10.810802+00:00
-- url     : https://prove2.me/theorems/760ff49c-3b7c-5162-b58d-3928aba3e68c
-- title:
--   Br: span of cols
-- statement:
--   The Br construction uses the span of cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/DefNOfFact.lean#L11-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/DefNOfFact.lean#L11-L26

import Definitions.hex_8e.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_MulLatMulLat
import Definitions.hex_8d.hex_e5.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_HformSmulRightB
import Definitions.hex_0d.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_ExistsUnitaryOneDetEq
import Definitions.hex_7f.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_DefNOfFact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField Formalism.UG Matrix

theorem Formalism.L2.GlobalTheoryTheory.Br.span_of_cols {E : Type} [Field E] {N n : ℕ} (hN : n + 1 = N) (A : Matrix (Fin N) (Fin n) E) (z : Fin N → E)
    (hA : Function.Injective A.mulVec) (hz : ∀ x, A *ᵥ x ≠ z) :
    ∀ y, ∃ (x : Fin n → E) (s : E), y = A *ᵥ x + s • z := by sorry
