-- Prove2me | Theorems.hex_d3.hex_95.Thm_PositivityTheory_SiegelWeilFormula_Gen_W_unr_prod
-- name    : PositivityTheory.SiegelWeilFormula.Gen.W.unr_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:08:21.937326+00:00
-- url     : https://prove2.me/theorems/d395fb0f-bab7-5174-9714-9f110b5b9495
-- title:
--   W: unr prod
-- statement:
--   The W construction uses the unr prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerGlobalFactors/UnrPDifferentiable.lean#L62-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerGlobalFactors/UnrPDifferentiable.lean#L62-L82

import Definitions.hex_91.hex_52.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenOf
import Definitions.hex_7b.hex_65.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerHalf
import Definitions.hex_ff.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_UnrPDifferentiable
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gen.W
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw Filter
open scoped TensorProduct Matrix

theorem PositivityTheory.SiegelWeilFormula.Gen.W.unr_prod {F : Type} [Field F] [NumberField F] (n M : ℕ) (S : Set (HeightOneSpectrum (𝓞 F)))
    (e : HeightOneSpectrum (𝓞 F) → ℤˣ) :
    ∃ D : ℂ → ℂ, DifferentiableOn ℂ D {z | 0 < z.re} ∧ ∀ z : ℂ, 0 < z.re →
      HasProd (fun v : ↥Sᶜ => unrP n M (e v) (Ideal.absNorm v.1.asIdeal) z) (D z) := by sorry
