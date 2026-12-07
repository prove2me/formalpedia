-- Prove2me | Theorems.hex_a8.hex_8a.Thm_GlobalTheory_CompanionTheory_GunrInert_delta_props
-- name    : GlobalTheory.CompanionTheory.GunrInert.delta_props
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:25:12.978483+00:00
-- url     : https://prove2.me/theorems/a88ab543-1947-5c8e-b1df-14fa67348886
-- title:
--   Gunr Inert: delta props
-- statement:
--   The Gunr Inert construction uses the delta props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticConditionFive.lean#L240-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticConditionFive.lean#L240-L249

import Mathlib
import Definitions.hex_b6.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_QuadAtOf
import Definitions.hex_23.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalEndomorphisms_HenselRoot
import Definitions.hex_e9.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUTr
import Definitions.hex_1c.hex_76.Def_GroundTheory_GlobalFields_IdeleGroups_InfiniteProjInfiniteEmbeddingOfNe
import Definitions.hex_ab.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticConditionFive
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrInert
open PositivityTheory.PfSWUS.Loc
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gunr
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.GunrInert.delta_props {σ : E →ₐ[F] E} (hσ : IsCMExt F E σ) (bs : Module.Basis (Fin 2) F E) :
    σ (bs 0 * σ (bs 1) - bs 1 * σ (bs 0)) = -(bs 0 * σ (bs 1) - bs 1 * σ (bs 0)) ∧
    (bs 0 * σ (bs 1) - bs 1 * σ (bs 0)) * (bs 0 * σ (bs 1) - bs 1 * σ (bs 0)) =
      algebraMap F E (Algebra.discr F (⇑bs)) := by sorry
