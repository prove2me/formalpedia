-- Prove2me | Theorems.hex_5b.hex_e2.Thm_Formalism_MainNotions_ColumnSystems_Pf_chWt_single
-- name    : Formalism.MainNotions.ColumnSystems.Pf.chWt_single
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:45:30.735423+00:00
-- url     : https://prove2.me/theorems/5be2f370-cd55-5d6c-8e25-5f4ef7f421ca
-- title:
--   Pf: ch Wt single
-- statement:
--   The Pf construction uses the ch Wt single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RecursionWithDensities.lean#L75-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RecursionWithDensities.lean#L75-L88

import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_b3.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RecursionWithDensities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.PolBridge
variable {K : Type} [Field K] [CharZero K] {N r : ℕ} [NeZero r]

theorem Formalism.MainNotions.ColumnSystems.Pf.chWt_single (LL : ChainLetters N) (j : ℕ) (a : Fin N) (e : Fin r) :
    chWt LL j (0 : Fin r) (Finsupp.single (a, e) 1) =
      if (a : ℕ) < j then (if LL.vec a = true then (if e = 0 then 1 else 0) else (if e = 0 then -1 else 0)) else 0 := by sorry
