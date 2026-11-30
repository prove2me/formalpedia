-- Prove2me | Theorems.hex_ae.hex_d2.Thm_P2M_Formalism_GM_FrozenVariableComponents_coeff__pderiv_castSucc_bf4fdb97c4a1
-- name    : P2M_Formalism_GM_FrozenVariableComponents_coeff__pderiv_castSucc_bf4fdb97c4a1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T23:56:33.968557+00:00
-- url     : https://prove2.me/theorems/aed23e8f-6c9f-45e2-a0bb-f4621c4cb09a
-- title:
--   P2 M Formalism GM Frozen Variable Components coeff  pderiv cast Succ bf4fdb97c4a1: P2 M Formalism GM Frozen Variable Components coeff  pderiv cast Succ bf4fdb97c4a1
-- statement:
--   The P2 M Formalism GM Frozen Variable Components coeff  pderiv cast Succ bf4fdb97c4a1 construction uses the P2 M Formalism GM Frozen Variable Components coeff  pderiv cast Succ bf4fdb97c4a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/FreezeY.lean#L182-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/FreezeY.lean#L182-L189

import Definitions.hex_a2.hex_6e.Def_Formalism_MahlerMeasure_IsFrozenInv
import Definitions.hex_1f.hex_2f.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_FreezeY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM Formalism.GM.FrozenVariableComponents
open MvPolynomial Finset
variable {K : Type*} [CommRing K] {N r : ℕ}

theorem P2M_Formalism_GM_FrozenVariableComponents_coeff__pderiv_castSucc_bf4fdb97c4a1 (b : Fin r →₀ ℕ) (i : Fin N) (c : Fin r)
    (G : MvPolynomial (Fin (N + 1) × Fin r) K) :
    coeffη b (pderiv (Fin.castSucc i, c) G) = pderiv (i, c) (coeffη b G) := by sorry

alias «Formalism».«GM».«FrozenVariableComponents».«coeffη_pderiv_castSucc» := P2M_Formalism_GM_FrozenVariableComponents_coeff__pderiv_castSucc_bf4fdb97c4a1
