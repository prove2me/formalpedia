-- Prove2me | Theorems.hex_cd.hex_9e.Thm_Formalism_L2_DIV_bc_polOfVV_comap
-- name    : Formalism.L2.DIV.bc_polOfVV_comap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:54:02.448332+00:00
-- url     : https://prove2.me/theorems/cd9ec74b-9bc2-5109-930a-8252f1ce4a61
-- title:
--   DIV: bc pol Of VV comap
-- statement:
--   The DIV construction uses the bc pol Of VV comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L674-L681
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L674-L681

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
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
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.DIV.bc_polOfVV_comap (lam : ι → DomWeight n) (N : Submodule (𝓞 K) (Pol K ι n)) (hN : ∀ F ∈ N, F ∈ VV K lam) :
    polOfVV lam (N.comap ((VV K lam).subtype.restrictScalars (𝓞 K))) = N := by sorry
