-- Prove2me | Theorems.hex_b5.hex_0f.Thm_GlobalTheory_CompanionTheory_GunrJt_range_emb
-- name    : GlobalTheory.CompanionTheory.GunrJt.range_emb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:28:09.007377+00:00
-- url     : https://prove2.me/theorems/b50f9912-d981-5389-b59a-eefca2ed51a4
-- title:
--   Gunr Jt: range emb
-- statement:
--   The Gunr Jt construction uses the range emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelJointReduction.lean#L148-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelJointReduction.lean#L148-L157

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_a3.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeriesEqDens
import Definitions.hex_3c.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeVolumeUnramifiedStatement
import Definitions.hex_93.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelCharactersUnramifiedStatement
import Definitions.hex_66.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelJointReduction
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_5e.hex_64.Thm_GlobalTheory_AdelicU_range_emb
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrJt
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gunr Filter
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {M n d : ℕ} {J : Matrix (Fin M) (Fin M) E} {T : Matrix (Fin n) (Fin n) E}
  {bs : Module.Basis (Fin d) F E} {v : HeightOneSpectrum (𝓞 F)} {ψv : Fv F v → ℂ} {S : Subring (Fv F v ⊗[F] E)}
  {σS : S →+* S} {ϖ : Fv F v} {ε : ℤ}

theorem GlobalTheory.CompanionTheory.GunrJt.range_emb (hG : GoodLoc σ J T bs v ψv S σS ϖ ε) :
    Set.range (emb S M n) = (latV bs v : Set (Fin n → Fin M → Fv F v ⊗[F] E)) := by sorry
