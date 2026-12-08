-- Prove2me | Theorems.hex_6b.hex_bd.Thm_P2M_Formalism_L2_KerInert_adjGen_top__fc6bc8f01c56
-- name    : P2M_Formalism_L2_KerInert_adjGen_top__fc6bc8f01c56
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:57:12.005742+00:00
-- url     : https://prove2.me/theorems/6bbd09f1-f615-5d28-85a3-474251f47688
-- title:
--   P2 M Formalism L2 Ker Inert adj Gen top  fc6bc8f01c56: P2 M Formalism L2 Ker Inert adj Gen top  fc6bc8f01c56
-- statement:
--   The P2 M Formalism L2 Ker Inert adj Gen top  fc6bc8f01c56 construction uses the P2 M Formalism L2 Ker Inert adj Gen top  fc6bc8f01c56 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/HalfTorsionNotMemCmLattice.lean#L269-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/HalfTorsionNotMemCmLattice.lean#L269-L282

import Mathlib
import Definitions.hex_8f.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementCurve
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_14.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticDedekindZeta_LocOdd
import Definitions.hex_91.hex_2a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HalfTorsionNotMemCmLattice
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.MainNotions Formalism.FrobeniusOrbits
open Formalism.L2.Th1.H (cmL CmOK)
variable {R : Ranks}

theorem P2M_Formalism_L2_KerInert_adjGen_top__fc6bc8f01c56 {E : Type*} [Field E] [Algebra ℚ E] (x : E) :
    IntermediateField.adjoin ℚ {IntermediateField.AdjoinSimple.gen ℚ x} = ⊤ := by sorry

alias «Formalism».«L2».«KerInert».«adjGen_top'» := P2M_Formalism_L2_KerInert_adjGen_top__fc6bc8f01c56
