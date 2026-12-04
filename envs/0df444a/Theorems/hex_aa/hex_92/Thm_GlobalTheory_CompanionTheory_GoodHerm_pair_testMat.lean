-- Prove2me | Theorems.hex_aa.hex_92.Thm_GlobalTheory_CompanionTheory_GoodHerm_pair_testMat
-- name    : GlobalTheory.CompanionTheory.GoodHerm.pair_testMat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:11:55.126536+00:00
-- url     : https://prove2.me/theorems/aa9296ca-f057-5770-b0db-d024cb22c1c1
-- title:
--   Good Herm: pair test Mat
-- statement:
--   The Good Herm construction uses the pair test Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralHermitianVolumeOne.lean#L256-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralHermitianVolumeOne.lean#L256-L268

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_22.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralHermitianVolumeOne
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GoodHerm
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.SiegelWeilFormula.Gunr PositivityTheory.PfSWUS.Loc Topology
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {M n d : ℕ} {J : Matrix (Fin M) (Fin M) E} {T : Matrix (Fin n) (Fin n) E}
  {bs : Module.Basis (Fin d) F E} {v : HeightOneSpectrum (𝓞 F)} {ψv : Fv F v → ℂ} {S : Subring (Fv F v ⊗[F] E)}
  {σS : S →+* S} {ϖ : Fv F v} {ε : ℤ}

theorem GlobalTheory.CompanionTheory.GoodHerm.pair_testMat (bs : Module.Basis (Fin d) F E) (hG : GoodLoc σ J T bs v ψv S σS ϖ ε) (a b : Fin n)
    {s : Fv F v ⊗[F] E} (hs : s ∈ S) (y : HermR (Fv F v) σ n) :
    pairHerm (Fv F v) σ n ⟨testMat σ a b s, testMat_mem hG a b hs⟩ y =
      Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (s * (y : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) b a) := by sorry
