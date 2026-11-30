-- Prove2me | Theorems.hex_bb.hex_63.Thm_Formalism_L2_Theta_PhiYupTied_kernel
-- name    : Formalism.L2.Theta.PhiYupTied.kernel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:22:22.430907+00:00
-- url     : https://prove2.me/theorems/bb636381-6a42-5f23-9e09-208f527bf128
-- title:
--   Phi Yup Tied: kernel
-- statement:
--   The Phi Yup Tied construction uses the kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/LemmasWeil.lean#L220-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/LemmasWeil.lean#L220-L227

import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : ThetaX D} {T : ThetaTied D X}

theorem Formalism.L2.Theta.PhiYupTied.kernel {Wl : WeilTied D X T} (h : PhiYupTied Wl) (μ : D.what₂.Tup) (j : ℕ) (hj : j < D.R.m)
    (g : GA D (D.sp.Y (j + 1))) (k : GA D (D.sp.Y j)) :
    Wl.evS _ _ (Wl.om _ _ (X.carY μ (j + 1) j) (X.carY μ (j + 1) (j + 1)) (k, g) (X.PhiYup μ j)) 0 =
      Wl.evS _ _ (Wl.om _ _ (X.carY μ (j + 1) (j + 1)) (X.carY μ (j + 1) j) (g, k) (X.PhiY μ j)) 0 := by sorry
