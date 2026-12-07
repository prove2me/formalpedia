-- Prove2me | Theorems.hex_4a.hex_ce.Thm_GlobalTheory_CompanionTheory_DiscriminantUnit_trace_field
-- name    : GlobalTheory.CompanionTheory.DiscriminantUnit.trace_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:06:34.186241+00:00
-- url     : https://prove2.me/theorems/4ace6722-fcf4-5584-a303-60efd9985662
-- title:
--   Discriminant Unit: trace field
-- statement:
--   The Discriminant Unit construction uses the trace field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticConditionFour.lean#L53-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticConditionFour.lean#L53-L61

import Mathlib
import Definitions.hex_b6.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_QuadAtOf
import Definitions.hex_d6.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticConditionFour
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6c.hex_65.Thm_GlobalTheory_FockCompare_SymplVal_trace_field

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiscriminantUnit
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gunr
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.CompanionTheory.DiscriminantUnit.trace_field (h : IsCMExt F E σ) (e : E) :
    algebraMap F E (Algebra.trace F E e) = e + σ e := by sorry
