-- Prove2me | Theorems.hex_75.hex_8a.Thm_Formalism_L2_Col_twAn_sumB
-- name    : Formalism.L2.Col.twAn_sumB
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T17:21:54.192487+00:00
-- url     : https://prove2.me/theorems/758aef0b-2551-51bd-90fb-baddb5289dc6
-- title:
--   Col: tw An sum B
-- statement:
--   The Col construction uses the tw An sum B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L351-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L351-L368

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [CharZero E] [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Formalism.L2.Col.twAn_sumB {q A B : ℕ} (hq : (q : E) ≠ 0) (G : (ι → E) → K)
    (hinv : ∀ a b : ι → ℕ, G (fun f => twAnPhi q A (a f + q ^ (A + B) * b f)) = G (fun f => twAnPhi q A (a f))) :
    ∑ k : ι → Fin (q ^ (A + B + 1)), G (fun f => twAnPhi q A (k f)) =
      (q ^ Fintype.card ι : K) * ∑ k : ι → Fin (q ^ (A + B)), G (fun f => twAnPhi q A (k f)) := by sorry
