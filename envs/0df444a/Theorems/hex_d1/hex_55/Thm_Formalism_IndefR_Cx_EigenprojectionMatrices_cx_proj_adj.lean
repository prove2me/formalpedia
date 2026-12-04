-- Prove2me | Theorems.hex_d1.hex_55.Thm_Formalism_IndefR_Cx_EigenprojectionMatrices_cx_proj_adj
-- name    : Formalism.IndefR.Cx.EigenprojectionMatrices.cx_proj_adj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:14:28.932428+00:00
-- url     : https://prove2.me/theorems/d155a3d9-1780-5555-9042-063b95ca5fb7
-- title:
--   Eigenprojection Matrices: cx proj adj
-- statement:
--   The Eigenprojection Matrices construction uses the cx proj adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxCutEP.lean#L243-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxCutEP.lean#L243-L274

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
variable {n d : ℕ} {I : Type}
variable (N : I → Matrix (Fin n) (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ)

theorem Formalism.IndefR.Cx.EigenprojectionMatrices.cx_proj_adj (hA : A.PosDef) (adj : ∀ i, ∃ i', A * N i = (N i')ᴴ * A)
    (hc : Col.PairComm (linF N)) (hs : Col.SplitOver (linF N)) (C : (I → ℂ) → Prop) :
    (LinearMap.toMatrix' (Col.eigProj hc hs C))ᴴ * A = A * LinearMap.toMatrix' (Col.eigProj hc hs C) := by sorry
