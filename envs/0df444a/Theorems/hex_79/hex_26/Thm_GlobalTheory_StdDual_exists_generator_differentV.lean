-- Prove2me | Theorems.hex_79.hex_26.Thm_GlobalTheory_StdDual_exists_generator_differentV
-- name    : GlobalTheory.StdDual.exists_generator_differentV
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:01:19.65513+00:00
-- url     : https://prove2.me/theorems/79261368-9d94-529d-9666-8ce589b12cb1
-- title:
--   Std Dual: exists generator different V
-- statement:
--   The Std Dual construction uses the exists generator different V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DualLatticeDifferentIndex.lean#L153-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DualLatticeDifferentIndex.lean#L153-L174

import Mathlib
import Definitions.hex_c9.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDualIndex
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_f1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TraceInfAlgebraMap
import Definitions.hex_61.hex_05.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualLatticeDifferentIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex GlobalTheory.Idele WithZero
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.StdDual
variable (F : Type) [Field F] [NumberField F]
variable {F}

theorem GlobalTheory.StdDual.exists_generator_differentV (v : HeightOneSpectrum (𝓞 F)) :
    ∃ y : v.adicCompletionIntegers F,
      Valued.v (y : Fv F v) = exp (FractionalIdeal.count F v (codiff F)) ∧
        differentV F v = Ideal.span {y} := by sorry
