-- Prove2me | Theorems.hex_84.hex_d1.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_F_facts
-- name    : Formalism.FourierDecayAlt.P.MAx2.J0.F_facts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:39:21.16559+00:00
-- url     : https://prove2.me/theorems/84d1f39b-7152-5b5b-a13b-7c2360eea80e
-- title:
--   J0: F facts
-- statement:
--   The J0 construction uses the F facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SquareIntegrableGammaZetabarInv.lean#L2472-L2508
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SquareIntegrableGammaZetabarInv.lean#L2472-L2508

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.J0
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}
variable {k : ℕ} {T T' : ℝ} {uu uu' : ℕ → ℝ}
local notation "PP" => Pz k T T' uu uu'

theorem Formalism.FourierDecayAlt.P.MAx2.J0.F_facts (hτ : 0 ≤ (PP).TT) {δ : ℝ} {ψ : S (PP).TT}
    (hψ : Van δ ψ) (hψ1 : Van δ (th ψ)) (hψ2 : Van δ (thb ψ))
    {b : A PP (DQ PP)} (hb : MulMat δ b) {U : M.Ty PP → S (PP).TT}
    (hU : ∀ π, L2 (U π) ∧ L2 (z * U π) ∧ L2 (gg * (zi * th (U π))) ∧ L2 (gg * (zbi * thb (U π)))) (π : M.Ty PP) :
    (∀ q, GR q ≤ δ → ev (ψ * actA PP b U π) q = 0) ∧ L2 (ψ * actA PP b U π) ∧ L2 (z * (ψ * actA PP b U π)) ∧
      L2 (gg * (zi * th (ψ * actA PP b U π))) ∧ L2 (gg * (zbi * thb (ψ * actA PP b U π))) := by sorry
