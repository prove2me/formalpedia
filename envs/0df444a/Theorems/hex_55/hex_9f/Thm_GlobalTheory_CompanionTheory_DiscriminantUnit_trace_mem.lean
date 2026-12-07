-- Prove2me | Theorems.hex_55.hex_9f.Thm_GlobalTheory_CompanionTheory_DiscriminantUnit_trace_mem
-- name    : GlobalTheory.CompanionTheory.DiscriminantUnit.trace_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:29:33.821755+00:00
-- url     : https://prove2.me/theorems/559f97ae-5969-50f5-a113-a4d84dfb4cd6
-- title:
--   Discriminant Unit: trace mem
-- statement:
--   The Discriminant Unit construction uses the trace mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticConditionFour.lean#L129-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticConditionFour.lean#L129-L137

import Mathlib
import Definitions.hex_b6.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_QuadAtOf
import Definitions.hex_d6.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticConditionFour
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
variable {d : ℕ} {bs : Module.Basis (Fin d) F E} {v : HeightOneSpectrum (𝓞 F)} {S : Subring (Fv F v ⊗[F] E)}

theorem GlobalTheory.CompanionTheory.DiscriminantUnit.trace_mem (hcar : (S : Set (Fv F v ⊗[F] E)) = Rv bs v) {a : Fv F v ⊗[F] E} (ha : a ∈ S) :
    Algebra.trace (Fv F v) (Fv F v ⊗[F] E) a ∈ v.adicCompletionIntegers F := by sorry
