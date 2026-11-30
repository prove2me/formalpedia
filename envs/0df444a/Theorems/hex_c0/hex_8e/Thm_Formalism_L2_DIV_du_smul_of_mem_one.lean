-- Prove2me | Theorems.hex_c0.hex_8e.Thm_Formalism_L2_DIV_du_smul_of_mem_one
-- name    : Formalism.L2.DIV.du_smul_of_mem_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T06:41:50.87804+00:00
-- url     : https://prove2.me/theorems/c08e2e84-5c04-46c4-ad8e-ac12231030e3
-- title:
--   DIV: du smul of mem one
-- statement:
--   The DIV construction uses the du smul of mem one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/TauLatticeLatticeHolds.lean#L224-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/TauLatticeLatticeHolds.lean#L224-L228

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
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem Formalism.L2.DIV.du_smul_of_mem_one {W : Type} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
    (N : Submodule (𝓞 K) W) {c : K} (hc : c ∈ (1 : Submodule (𝓞 K) K)) {z : W} (hz : z ∈ N) : c • z ∈ N := by sorry
