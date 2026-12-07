-- Prove2me | Theorems.hex_bc.hex_92.Thm_GlobalTheory_CompanionTheory_ParCocompact_idele_norm
-- name    : GlobalTheory.CompanionTheory.ParCocompact.idele_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:30:04.050142+00:00
-- url     : https://prove2.me/theorems/bc92b9c8-af3b-5f9d-8086-c61bad652468
-- title:
--   Par Cocompact: idele norm
-- statement:
--   The Par Cocompact construction uses the idele norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviMinimalIdeleHermitianBound.lean#L174-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviMinimalIdeleHermitianBound.lean#L174-L183

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
import Definitions.hex_36.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbs
import Definitions.hex_86.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviMinimalIdeleHermitianBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.ParCocompact
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParCocompact
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n r : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}

theorem GlobalTheory.CompanionTheory.ParCocompact.idele_norm (h : IsCMExt F E σ) (u : (AF F ⊗[F] E)ˣ) (hu : GlobalTheory.Doubling.absE F E u = 1) :
    ∃ t : GroundTheory.Global.IdeleGroup F, (GroundTheory.Global.IdeleGroup.ideleModule F t : ℝ) = 1 ∧
      algebraMap (AF F) (AF F ⊗[F] E) (t : AF F) = u.1 * Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF F) σ u.1 := by sorry
