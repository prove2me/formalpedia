-- Prove2me | Theorems.hex_b7.hex_69.Thm_GlobalTheory_RegroupDenom_mem_inf_frac
-- name    : GlobalTheory.RegroupDenom.mem_inf_frac
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:04:27.339448+00:00
-- url     : https://prove2.me/theorems/b7696d53-3df4-53c4-80d6-b90e47ca6e99
-- title:
--   Regroup Denom: mem inf frac
-- statement:
--   The Regroup Denom construction uses the mem inf frac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealIntersectionNormSeriesBound.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealIntersectionNormSeriesBound.lean#L15-L20

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_cc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealIntersectionNormSeriesBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.RegroupDenom

theorem GlobalTheory.RegroupDenom.mem_inf_frac {K : Type} [Field K] [NumberField K]
    {A B : FractionalIdeal (nonZeroDivisors (𝓞 K)) K} {x : K} :
    x ∈ A ⊓ B ↔ x ∈ A ∧ x ∈ B := by sorry
