-- Prove2me | Theorems.hex_7a.hex_32.Thm_PositivityTheory_SiegelWeilFormula_GReal_phi_mul_psi
-- name    : PositivityTheory.SiegelWeilFormula.GReal.phi_mul_psi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:08:19.259992+00:00
-- url     : https://prove2.me/theorems/7a32b2e3-bdd5-5d49-ac26-a61dcbe7bfeb
-- title:
--   GReal: phi mul psi
-- statement:
--   The GReal construction uses the phi mul psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealGaussianTraces/GramPreimageBox.lean#L49-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealGaussianTraces/GramPreimageBox.lean#L49-L68

import Definitions.hex_da.hex_fb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_TraceReOfHerm
import Definitions.hex_ba.hex_a4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_GramPreimageBox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.GReal
open HeckeCharacterZeroLocus.SiegelWeilU NumberField MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula.Gen
open scoped TensorProduct Matrix NNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.SiegelWeilFormula.GReal.phi_mul_psi (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) (ψ : AddChar (AF F) ℂ) {ι : Type} [Fintype ι]
    (θ : ι → (Ainf F ⊗[F] E →+* ℂ)) (l : ι → ℝ) (hP : IsPlaces σ ψ θ l) {M n : ℕ} (J : Matrix (Fin M) (Fin M) E)
    (ε : ι → Fin M → Bool) (fr : ι → GL (Fin M) ℂ) (hfr : IsFrames J θ ε fr) (g : ι → GL (Fin n) ℂ) (P : ι → PX M n)
    (b : HermR (Ainf F) σ n) (Y : Fin n → Fin M → Ainf F ⊗[F] E) :
    phiInf θ l fr g P Y * psiInf F ψ (trPair (Ainf F) (b : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) (gramR (Ainf F) σ J Y)) =
      ∏ i, (evX (P i) (crdAll θ fr g Y i) * gs (2 * Real.pi * |l i|) (crdAll θ fr g Y i) *
        Complex.exp (Complex.I * ((2 * Real.pi * l i : ℝ) : ℂ) *
          (herm (ybAll σ θ g b i) * gramX (ε i) (crdAll θ fr g Y i)).trace)) := by sorry
