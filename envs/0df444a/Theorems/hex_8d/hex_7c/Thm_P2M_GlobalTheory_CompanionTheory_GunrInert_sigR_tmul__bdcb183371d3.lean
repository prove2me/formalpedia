-- Prove2me | Theorems.hex_8d.hex_7c.Thm_P2M_GlobalTheory_CompanionTheory_GunrInert_sigR_tmul__bdcb183371d3
-- name    : P2M_GlobalTheory_CompanionTheory_GunrInert_sigR_tmul__bdcb183371d3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:18:31.576592+00:00
-- url     : https://prove2.me/theorems/8d7cb70f-d436-5205-bfc8-4e9b420d70cf
-- title:
--   P2 M Global Theory Companion Theory Gunr Inert sig R tmul  bdcb183371d3: P2 M Global Theory Companion Theory Gunr Inert sig R tmul  bdcb183371d3
-- statement:
--   The P2 M Global Theory Companion Theory Gunr Inert sig R tmul  bdcb183371d3 construction uses the P2 M Global Theory Companion Theory Gunr Inert sig R tmul  bdcb183371d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticConditionFive.lean#L284-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticConditionFive.lean#L284-L285

import Mathlib
import Definitions.hex_b6.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_QuadAtOf
import Definitions.hex_23.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalEndomorphisms_HenselRoot
import Definitions.hex_e9.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUTr
import Definitions.hex_1c.hex_76.Def_GroundTheory_GlobalFields_IdeleGroups_InfiniteProjInfiniteEmbeddingOfNe
import Definitions.hex_ab.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticConditionFive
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

theorem P2M_GlobalTheory_CompanionTheory_GunrInert_sigR_tmul__bdcb183371d3 (σ : E →ₐ[F] E) {v : HeightOneSpectrum (𝓞 F)} (s : Fv F v) (x : E) :
    sigR (Fv F v) σ (s ⊗ₜ[F] x) = s ⊗ₜ[F] σ x := by sorry

alias «GlobalTheory».«CompanionTheory».«GunrInert».«sigR_tmul'» := P2M_GlobalTheory_CompanionTheory_GunrInert_sigR_tmul__bdcb183371d3
