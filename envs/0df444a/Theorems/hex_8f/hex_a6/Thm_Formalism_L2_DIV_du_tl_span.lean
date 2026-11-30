-- Prove2me | Theorems.hex_8f.hex_a6.Thm_Formalism_L2_DIV_du_tl_span
-- name    : Formalism.L2.DIV.du_tl_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:50:48.894069+00:00
-- url     : https://prove2.me/theorems/8fa6373d-173e-470b-b9be-18d2ab090277
-- title:
--   DIV: du tl span
-- statement:
--   The DIV construction uses the du tl span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/TauLatticeLatticeHolds.lean#L43-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/TauLatticeLatticeHolds.lean#L43-L53

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {n : ℕ}

theorem Formalism.L2.DIV.du_tl_span (φ : E →+* K) (S : Set (Fin n → E)) :
    du_tl φ (Submodule.span (𝓞 E) S) = Submodule.span (𝓞 K) (du_f φ '' S) := by sorry
