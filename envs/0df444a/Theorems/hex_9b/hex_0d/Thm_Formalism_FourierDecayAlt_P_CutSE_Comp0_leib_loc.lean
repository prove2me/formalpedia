-- Prove2me | Theorems.hex_9b.hex_0d.Thm_Formalism_FourierDecayAlt_P_CutSE_Comp0_leib_loc
-- name    : Formalism.FourierDecayAlt.P.CutSE.Comp0.leib_loc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:14:13.188994+00:00
-- url     : https://prove2.me/theorems/9b0d7b41-e609-554f-8806-8000c05e345d
-- title:
--   Comp0: leib loc
-- statement:
--   The Comp0 construction uses the leib loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SpectralCompositionZero.lean#L65-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SpectralCompositionZero.lean#L65-L114

import Definitions.hex_b3.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpR
import Definitions.hex_3c.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFOpOKMulGPf
import Definitions.hex_ff.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellVanishingOfCommute
import Definitions.hex_d3.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SpectralCompositionZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Matrix ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutSE.Comp0
variable {k r : ℕ} {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E']

theorem Formalism.FourierDecayAlt.P.CutSE.Comp0.leib_loc {O UU : Set (B.Mat k r)} (hO : IsOpen O) (hOU : ∀ g ∈ B.GV k r, g ∈ O → g ∈ UU)
    (g : B.Mat k r) (hg : g ∈ B.GV k r) (hgO : g ∈ O) (M : ℝ) (w : List (Bool × B.Mat k r)) :
    ∀ (a : B.Mat k r → (E →L[ℂ] E')) (Φ : B.Mat k r → E), (∀ x ∈ w, B.inLie k r x.2) →
      B.CkOn ⊤ UU a → B.CkOn ⊤ UU Φ →
      (∀ w₁ w₂ : List (Bool × B.Mat k r), w₁.Sublist w → w₂.Sublist w → w₁.length + w₂.length = w.length →
        ‖BetaSesquilinearity.Dw w₁ a g‖ * ‖BetaSesquilinearity.Dw w₂ Φ g‖ ≤ M) →
      ‖BetaSesquilinearity.Dw w (BetaSesquilinearity.ap a Φ) g‖ ≤ 2 ^ w.length * M := by sorry
