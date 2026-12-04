-- Prove2me | Theorems.hex_aa.hex_1a.Thm_GlobalTheory_CompanionTheory_GoodHerm_GoodAt_sig_mem
-- name    : GlobalTheory.CompanionTheory.GoodHerm.GoodAt.sig_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:11:20.266964+00:00
-- url     : https://prove2.me/theorems/aa1af0ed-f557-5b63-838b-8af5159c5edb
-- title:
--   Good At: sig mem
-- statement:
--   The Good At construction uses the sig mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralHermitianVolumeOne.lean#L214-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralHermitianVolumeOne.lean#L214-L218

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_22.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralHermitianVolumeOne
import Theorems.hex_af.hex_c2.Thm_GlobalTheory_SmoothForms_Reduce_sig_mem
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
open GlobalTheory.CompanionTheory.GoodHerm.GoodAt
variable (hG : GoodLoc σ J T bs v ψv S σS ϖ ε)
include hG

theorem GlobalTheory.CompanionTheory.GoodHerm.GoodAt.sig_mem {s : Fv F v ⊗[F] E} (hs : s ∈ S) : sigR (Fv F v) σ s ∈ S := by sorry
