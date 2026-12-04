-- Prove2me | Theorems.hex_d4.hex_84.Thm_Formalism_IndefR_Cx_EigenprojectionMatrices_tV_adj
-- name    : Formalism.IndefR.Cx.EigenprojectionMatrices.tV_adj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:14:34.048893+00:00
-- url     : https://prove2.me/theorems/d4849cab-5e2a-5618-852c-893ef2c96aad
-- title:
--   Eigenprojection Matrices: t V adj
-- statement:
--   The Eigenprojection Matrices construction uses the t V adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxCutEP.lean#L518-L528
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxCutEP.lean#L518-L528

import Mathlib
import Definitions.hex_a0.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutE
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_d8.hex_bd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutEP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.DIV.CyclotomicLifting
open Formalism.IndefR.Cx.EigenprojectionMatrices
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {v0 : InfinitePlace K} {s : ℕ} {Z : Submodule K B.S.Forms}

theorem Formalism.IndefR.Cx.EigenprojectionMatrices.tV_adj (h : BlockHyp B ℓ v0 s) (hH : B.OkH) (i : B.Pl × ℕ) :
    ∃ i', B.HV ℓ * tV B ℓ i = (tV B ℓ i')ᴴ * B.HV ℓ := by sorry
