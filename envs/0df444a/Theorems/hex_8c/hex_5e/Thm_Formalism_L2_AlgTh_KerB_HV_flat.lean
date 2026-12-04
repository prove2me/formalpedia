-- Prove2me | Theorems.hex_8c.hex_5e.Thm_Formalism_L2_AlgTh_KerB_HV_flat
-- name    : Formalism.L2.AlgTh.KerB.HV_flat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:40:03.403004+00:00
-- url     : https://prove2.me/theorems/8c5e040a-8fcd-5e5f-873e-4999d5e7735e
-- title:
--   Ker B: HV flat
-- statement:
--   The Ker B construction uses the HV flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/CardTwoSidedQuotient.lean#L247-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/CardTwoSidedQuotient.lean#L247-L251

import Definitions.hex_9e.hex_a5.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KernelIndexForm
import Definitions.hex_53.hex_51.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_XiConn
import Definitions.hex_e1.hex_29.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_DvdOfNormIntCastLt
import Definitions.hex_c1.hex_17.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_CardTwoSidedQuotient
import Theorems.hex_3f.hex_6d.Thm_Formalism_L2_Th1_H_semicharacterBasic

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

theorem Formalism.L2.AlgTh.KerB.HV_flat (sc : ℝ) (z w : DVar T a b → ℂ) :
    HV sc (flat T a b z) (flat T a b w) = matH (hSc T a b sc) z w := by sorry
