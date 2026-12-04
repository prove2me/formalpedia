-- Prove2me | Theorems.hex_cf.hex_b2.Thm_GlobalTheory_CompanionTheory_GunrVol_alg_mem
-- name    : GlobalTheory.CompanionTheory.GunrVol.alg_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:54:57.195828+00:00
-- url     : https://prove2.me/theorems/cfb24480-e130-5df3-a786-9e81e8fbca55
-- title:
--   Gunr Vol: alg mem
-- statement:
--   The Gunr Vol construction uses the alg mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeVolumeUnramified.lean#L144-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeVolumeUnramified.lean#L144-L151

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_96.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicIntegersCompact_IsCompactAdicCompletionIntegers
import Definitions.hex_c3.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SelfDualVol
import Definitions.hex_04.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeVolumeUnramified
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrVol
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct
open PositivityTheory.SiegelWeilFormula.Gunr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {M n d : ℕ} {J : Matrix (Fin M) (Fin M) E} {T : Matrix (Fin n) (Fin n) E}
  {bs : Module.Basis (Fin d) F E} {v : HeightOneSpectrum (𝓞 F)} {ψv : Fv F v → ℂ}
  {S : Subring (Fv F v ⊗[F] E)} {σS : S →+* S} {ϖ : Fv F v} {ε : ℤ}

theorem GlobalTheory.CompanionTheory.GunrVol.alg_mem (hG : GoodLoc σ J T bs v ψv S σS ϖ ε) {b : Fv F v}
    (hb : b ∈ v.adicCompletionIntegers F) :
    algebraMap (Fv F v) (Fv F v ⊗[F] E) b ∈ S := by sorry
