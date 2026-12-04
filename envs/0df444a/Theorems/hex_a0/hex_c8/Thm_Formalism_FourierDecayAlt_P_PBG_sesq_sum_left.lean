-- Prove2me | Theorems.hex_a0.hex_c8.Thm_Formalism_FourierDecayAlt_P_PBG_sesq_sum_left
-- name    : Formalism.FourierDecayAlt.P.PBG.sesq_sum_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:55:03.576524+00:00
-- url     : https://prove2.me/theorems/a0c849bb-9e9e-54f4-a605-5045fc0a190a
-- title:
--   PBG: sesq sum left
-- statement:
--   The PBG construction uses the sesq sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGWave.lean#L20-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGWave.lean#L20-L38

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Definitions.hex_b3.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFVnice
import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
import Theorems.hex_f1.hex_de.Thm_Formalism_FourierDecayAlt_P_Dx1_sesq_sum_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  (Dv : V → Prop) (Dv' : V' → Prop) (f : V → V' → ℂ)

theorem Formalism.FourierDecayAlt.P.PBG.sesq_sum_left (h0 : Dv 0) (hadd : ∀ x y, Dv x → Dv y → Dv (x + y)) (hsmul : ∀ (c : ℂ) x, Dv x → Dv (c • x))
    (hf : ∀ x₁ x₂ y (c : ℂ), Dv x₁ → Dv x₂ → Dv' y → f (x₁ + c • x₂) y = f x₁ y + c * f x₂ y)
    {ι : Type} (s : Finset ι) (a : ι → ℂ) (v : ι → V) (hv : ∀ i, Dv (v i)) (y : V') (hy : Dv' y) :
    f (∑ i ∈ s, a i • v i) y = ∑ i ∈ s, a i * f (v i) y := by sorry
