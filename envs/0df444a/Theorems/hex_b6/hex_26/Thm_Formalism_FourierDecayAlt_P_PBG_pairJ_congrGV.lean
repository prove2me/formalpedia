-- Prove2me | Theorems.hex_b6.hex_26.Thm_Formalism_FourierDecayAlt_P_PBG_pairJ_congrGV
-- name    : Formalism.FourierDecayAlt.P.PBG.pairJ_congrGV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:53:06.95522+00:00
-- url     : https://prove2.me/theorems/b626255c-9748-5810-9d47-4c657d659d87
-- title:
--   PBG: pair J congr GV
-- statement:
--   The PBG construction uses the pair J congr GV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGCongr.lean#L232-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGCongr.lean#L232-L246

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PBG.pairJ_congrGV {ρ : ℕ} {X : Type} {w : List C.Letter}
    (Ξ : (Wd.Ix (Fin w.length) → B.Mat k ρ → X) → (Wd.Ix (Fin w.length) → B.Mat k ρ → X) → ℂ)
    (hΞ : ∀ x x' y y', (∀ a, ∀ g ∈ B.GV k ρ, x a g = y a g) → (∀ a, ∀ g ∈ B.GV k ρ, x' a g = y' a g) →
      Ξ x x' = Ξ y y') :
    ∀ (ys : List ℝ) (x y : Wd.Ix (Fin (KB.plusW ys w).length) → B.Mat k ρ → X)
      (x' y' : Wd.Ix (Fin (KB.minusW ys w).length) → B.Mat k ρ → X),
      (∀ a, ∀ g ∈ B.GV k ρ, x a g = y a g) → (∀ a, ∀ g ∈ B.GV k ρ, x' a g = y' a g) →
      KB.pairJ Ξ ys x x' = KB.pairJ Ξ ys y y'
  := by sorry
