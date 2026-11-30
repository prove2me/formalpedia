-- Prove2me | Theorems.hex_54.hex_43.Thm_Formalism_L2_DIV_ps_blockAct_injective
-- name    : Formalism.L2.DIV.ps_blockAct_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:47:12.100433+00:00
-- url     : https://prove2.me/theorems/54430f89-84d9-4b9c-a096-33888c5543af
-- title:
--   DIV: ps block Act injective
-- statement:
--   The DIV construction uses the ps block Act injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/PairingNondegenerateHolds.lean#L27-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/PairingNondegenerateHolds.lean#L27-L49

import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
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

theorem Formalism.L2.DIV.ps_blockAct_injective {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}
    (B : ι → Matrix (Fin n) (Fin n) K) (hB : ∀ τ, IsUnit (B τ).det) :
    Function.Injective (Formalism.GradedWeylDivisibility.blockAct K (n := n) B) := by sorry
