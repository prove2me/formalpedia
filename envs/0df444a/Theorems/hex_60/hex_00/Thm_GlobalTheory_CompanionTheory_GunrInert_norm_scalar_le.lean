-- Prove2me | Theorems.hex_60.hex_00.Thm_GlobalTheory_CompanionTheory_GunrInert_norm_scalar_le
-- name    : GlobalTheory.CompanionTheory.GunrInert.norm_scalar_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:23:57.343619+00:00
-- url     : https://prove2.me/theorems/600021e9-5a3a-5138-ab5f-59ebfee8b880
-- title:
--   Gunr Inert: norm scalar le
-- statement:
--   The Gunr Inert construction uses the norm scalar le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticConditionFive.lean#L340-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticConditionFive.lean#L340-L347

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

theorem GlobalTheory.CompanionTheory.GunrInert.norm_scalar_le {σ : E →ₐ[F] E} {bs : Module.Basis (Fin 2) F E} {v : HeightOneSpectrum (𝓞 F)}
    (hB : IntAt v (basisSet σ bs)) {S : Subring (Fv F v ⊗[F] E)}
    (hcar : (S : Set (Fv F v ⊗[F] E)) = Rv bs v) {c : Fv F v}
    (hc : algebraMap (Fv F v) (Fv F v ⊗[F] E) c ∈ S) : ‖c‖ ≤ 1 := by sorry
