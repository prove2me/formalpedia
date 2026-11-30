-- Prove2me | Theorems.hex_c0.hex_ba.Thm_Formalism_L2_DIV_ps_bVVfun_rat
-- name    : Formalism.L2.DIV.ps_bVVfun_rat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:49:29.884133+00:00
-- url     : https://prove2.me/theorems/c0ba02d1-0e22-5ca5-8a73-880a47aa9e46
-- title:
--   DIV: ps b VVfun rat
-- statement:
--   The DIV construction uses the ps b VVfun rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/PairingNondegenerateHolds.lean#L196-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/PairingNondegenerateHolds.lean#L196-L202

import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions

theorem Formalism.L2.DIV.ps_bVVfun_rat (K : Type) [Field K] [CharZero K] {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n)
    (i : VVIdx lam) : ∃ q : MvPolynomial (ι × Fin n × Fin n) ℚ, bVVfun K lam i = map (algebraMap ℚ K) q := by sorry
