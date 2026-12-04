-- Prove2me | Theorems.hex_b1.hex_3f.Thm_Formalism_L2_AlgTh_KerB_isReps_comap
-- name    : Formalism.L2.AlgTh.KerB.isReps_comap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:36:35.20714+00:00
-- url     : https://prove2.me/theorems/b13fb2d9-e391-55d4-aad0-75566471b0a0
-- title:
--   Ker B: is Reps comap
-- statement:
--   The Ker B construction uses the is Reps comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/CardTwoSidedQuotient.lean#L303-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/CardTwoSidedQuotient.lean#L303-L324

import Definitions.hex_9e.hex_a5.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KernelIndexForm
import Definitions.hex_53.hex_51.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_XiConn
import Definitions.hex_e1.hex_29.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_DvdOfNormIntCastLt
import Definitions.hex_c1.hex_17.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_CardTwoSidedQuotient
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_3f.hex_6d.Thm_Formalism_L2_Th1_H_semicharacterBasic
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (IsReps Sesq altE dualLat semicharacterBasic)
open Formalism.L2.Col (Fields Sp HomE IsSdLat)
open Formalism.L2.Ker (Amb VCx LamC BC AC HV alV repsOf brk SplitHyp)
open Formalism.L2.AlgTh.KerB
open Formalism.L2.Th1.H (matH Sesq altE IsHerm IsPosDef IsLat IsReps IsSelfDual opU sumU alphaQ qOf taylorMv Th)
open Formalism.L2.Ker (VCx DVar HV alV desc derivAt0 jetC)
variable {T : Type} [Fintype T] [DecidableEq T] {a b : ℕ}

theorem Formalism.L2.AlgTh.KerB.isReps_comap {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [DecidableEq V]
    (g : V ≃ₗ[ℂ] W) (L₁ L₂ : AddSubgroup W) (S : Finset W) (h : IsReps L₁ L₂ S) :
    IsReps (L₁.comap g.toLinearMap.toAddMonoidHom) (L₂.comap g.toLinearMap.toAddMonoidHom) (S.image g.symm) := by sorry
