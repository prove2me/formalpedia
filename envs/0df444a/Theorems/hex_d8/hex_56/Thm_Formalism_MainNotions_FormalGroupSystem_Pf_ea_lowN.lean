-- Prove2me | Theorems.hex_d8.hex_56.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_lowN
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.ea_lowN
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:15:51.472258+00:00
-- url     : https://prove2.me/theorems/d856da7b-854a-51cb-9225-d7dc2ae971c3
-- title:
--   Pf: ea low N
-- statement:
--   The Pf construction uses the ea low N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaGeCOfNorm.lean#L91-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaGeCOfNorm.lean#L91-L108

import Definitions.hex_16.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaRestSExpVOf
import Definitions.hex_51.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaNuTwoLeOne
import Definitions.hex_02.hex_68.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_EGaussK
import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [hp : Fact p.Prime] {X : Sys p}
attribute [instance] ea_NormExt.nf ea_NormExt.um ea_NormExt.a0 ea_NormExt.ac ea_NormExt.tw

theorem Formalism.MainNotions.FormalGroupSystem.Pf.ea_lowN (D : Formalism.BasicNotions.D7) (Y : Pend X) (hNm : ea_RestNorm Y) (hS : ea_RestSU X Y) (hA : admitted D X Y) (v : X.Pl)
    (j : ℕ) (P : X.ColCh j → MvPolynomial (X.ZA j) (MvPolynomial (X.FrI j) ℤ)) (g : ℝ)
    (hK : ∀ (K' : Type) [NormedField K'] [IsUltrametricDist K'] [Algebra (K0 p) K'] (vp : K')
      (u : Fin (X.G.P.n' v) → K') (F : MvPowerSeries (X.ZA j) K'), vp ^ (p ^ 2 - 1) = (p : K') →
      ‖(p : K')‖ = (p : ℝ)⁻¹ → (∀ s, ‖u s‖ ≤ 1) →
      ea_InClassA X (ea_ball K') j (X.hhA K' j v u) (atPi vp F) → ∀ (I : X.ColCh j) (n : X.FrI j →₀ ℕ),
      ‖MvPolynomial.coeff n (applyD (P I) F)‖ ≤ (p : ℝ) ^ (-g)) :
    ∀ U : MvPowerSeries (X.EA j ⊕ X.EA j) Y.Kc, IntR Y.Oc (inParamK p Y.Kc U) →
      ∀ (I : X.ColCh j) (n : X.FrI j →₀ ℕ),
        Y.geC (MvPolynomial.coeff n (applyD (P I)
          (X.ThZA Y.Kc j (MvPowerSeries.map (algebraMap (K0 p) Y.Kc) (expS p (-Y.PhAt j v)) * U)))) g := by sorry
