-- Prove2me | Theorems.hex_b0.hex_e8.Thm_Formalism_L2_DIV_ps_fockF_pos
-- name    : Formalism.L2.DIV.ps_fockF_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T06:29:28.989942+00:00
-- url     : https://prove2.me/theorems/b0e84df9-ab67-49a7-a560-b8b74cae1947
-- title:
--   DIV: ps fock F pos
-- statement:
--   The DIV construction uses the ps fock F pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/PairingNondegenerateHolds.lean#L51-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/PairingNondegenerateHolds.lean#L51-L70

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

theorem Formalism.L2.DIV.ps_fockF_pos {σ : Type} (f : MvPolynomial σ ℂ) (hf : f ≠ 0) : 0 < Formalism.REAL.fockF f f := by sorry
