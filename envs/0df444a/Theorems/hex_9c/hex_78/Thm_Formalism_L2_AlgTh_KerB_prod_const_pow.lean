-- Prove2me | Theorems.hex_9c.hex_78.Thm_Formalism_L2_AlgTh_KerB_prod_const_pow
-- name    : Formalism.L2.AlgTh.KerB.prod_const_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:35:05.886184+00:00
-- url     : https://prove2.me/theorems/9c785e85-4376-5b6b-8936-6299c7379d29
-- title:
--   Ker B: prod const pow
-- statement:
--   The Ker B construction uses the prod const pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/CardTwoSidedQuotient.lean#L337-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/CardTwoSidedQuotient.lean#L337-L340

import Definitions.hex_9e.hex_a5.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KernelIndexForm
import Definitions.hex_53.hex_51.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_XiConn
import Definitions.hex_e1.hex_29.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_DvdOfNormIntCastLt
import Definitions.hex_c1.hex_17.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_CardTwoSidedQuotient
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_3f.hex_6d.Thm_Formalism_L2_Th1_H_semicharacterBasic
import Theorems.hex_a6.hex_d6.Thm_Formalism_LT_LTL_prod_const_pow
import Theorems.hex_e2.hex_89.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_prod
import Theorems.hex_fa.hex_72.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_prod
import Theorems.hex_0c.hex_7b.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_prod
import Theorems.hex_42.hex_c3.Thm_ReciprocityTheory_ChartRestriction_L1_LowUnit_prod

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

theorem Formalism.L2.AlgTh.KerB.prod_const_pow {K : Type*} [CommMonoid K] {ι : Type*} (m : ι →₀ ℕ) (c : K) :
    (m.prod fun _ e => c ^ e) = c ^ m.degree := by sorry
