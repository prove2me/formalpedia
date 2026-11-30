-- Prove2me | Theorems.hex_cc.hex_71.Thm_Formalism_L2_Col_mti_map_bidet
-- name    : Formalism.L2.Col.mti_map_bidet
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T17:58:32.900814+00:00
-- url     : https://prove2.me/theorems/cc715e65-284c-5bfe-9b97-670dd11e0518
-- title:
--   Col: mti map bidet
-- statement:
--   The Col construction uses the mti map bidet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtIsoVal.lean#L110-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtIsoVal.lean#L110-L114

import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_17.hex_da.Def_Formalism_LocalToGlobal_Columns_MtIsoVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
open Formalism Formalism.L2 Formalism.L2.Col
variable {K K' : Type} [Field K] [Field K'] (s : K →+* K') {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.mti_map_bidet {r m Kk : ℕ} (sz : Fin Kk → ℕ) (hsz : ∀ k, sz k ≤ m) (I : ∀ k, Fin (sz k) → Fin r) :
    map s (Formalism.GradedWeylDivisibility.bideterminant K sz hsz I : MvPolynomial (Fin r × Fin m) K) = Formalism.GradedWeylDivisibility.bideterminant K' sz hsz I := by sorry
