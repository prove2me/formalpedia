-- Prove2me | Theorems.hex_ce.hex_87.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_fl_split
-- name    : Formalism.FourierDecayAlt.P.LeftFubiniLemmas.fl_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:49:52.360714+00:00
-- url     : https://prove2.me/theorems/ce87bcaa-d667-56f1-899e-0357a0616dd3
-- title:
--   Left Fubini Lemmas: fl split
-- statement:
--   The Left Fubini Lemmas construction uses the fl split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CornerBZero.lean#L219-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CornerBZero.lean#L219-L266

import Definitions.hex_bf.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffBumpG
import Definitions.hex_fc.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightCosetActionMeasurePreserving
import Definitions.hex_1d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBZero
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.LeftFubiniLemmas.fl_split (hGS : GaXiSplit) (hPR : PsiRight) (hPA : PsiRnAct) (hPM : PsiMuP)
    (Bj : B.RealPlaceData k ρ Wp Wq) (B0 : B.RealPlaceData k (p + ρ) Wp Wq) (hz' : B0.z' = liftVec k p ρ Bj.z')
    (hπ' : ∀ y : B.Mat k ρ, Bj.π' y = B0.π' (U.embG k p ρ y)) (σ : Equiv.Perm (Fin p)) (d : Fin p → ℂ)
    (H : B.Mat k (p + ρ) → (Wq →L[ℂ] Wp)) (g : B.Mat k ρ) (x : XL k p ρ σ) (y : XR k p ρ)
    (hx : GoodL Bj σ x) (hy : GoodR Bj y) :
    FL Bj (liftVec k p ρ Bj.z) (liftVec k p ρ Bj.z') σ d H g ((splitE σ).symm (x, y)) =
      ellL Bj σ x (KrI B0 H (sxL Bj σ x * U.mMap k p ρ (U.hMat σ d) g) (PsiR y)) := by sorry
