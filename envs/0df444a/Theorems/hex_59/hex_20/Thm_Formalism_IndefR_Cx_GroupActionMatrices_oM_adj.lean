-- Prove2me | Theorems.hex_59.hex_20.Thm_Formalism_IndefR_Cx_GroupActionMatrices_oM_adj
-- name    : Formalism.IndefR.Cx.GroupActionMatrices.oM_adj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:41:34.064155+00:00
-- url     : https://prove2.me/theorems/5920e93a-6206-53e8-b90e-95e86398bedb
-- title:
--   Group Action Matrices: o M adj
-- statement:
--   The Group Action Matrices construction uses the o M adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EquivFunOM.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EquivFunOM.lean#L50-L52

import Mathlib
import Definitions.hex_ac.hex_2c.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutPO
import Definitions.hex_ef.hex_89.Def_Formalism_LocalToGlobal_IndefiniteReal_EquivFunOM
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
open Formalism.DivisionValues Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.DIV.CyclotomicLifting Formalism.IndefR.Cx.EigenprojectionMatrices Formalism.IndefR.Cx.OrthogonalPartDecomposition
open Formalism.IndefR.Cx.GroupActionMatrices
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {v0 : InfinitePlace K} {s : ℕ} {Z : Submodule K B.S.Forms} {I : Type}
variable {op : I → Module.End K B.S.Forms}

theorem Formalism.IndefR.Cx.GroupActionMatrices.oM_adj (hO : OkOp B op) (i : I) : ∃ i', (oM B op i)ᴴ * B.S.H = B.S.H * oM B op i' := by sorry
