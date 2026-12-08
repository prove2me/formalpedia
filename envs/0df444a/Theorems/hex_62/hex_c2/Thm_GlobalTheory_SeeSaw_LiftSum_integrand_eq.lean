-- Prove2me | Theorems.hex_62.hex_c2.Thm_GlobalTheory_SeeSaw_LiftSum_integrand_eq
-- name    : GlobalTheory.SeeSaw.LiftSum.integrand_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T06:08:17.317839+00:00
-- url     : https://prove2.me/theorems/62c24bf5-8ea6-545b-b8f4-d266d5f4046d
-- title:
--   Lift Sum: integrand eq
-- statement:
--   The Lift Sum construction uses the integrand eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaLiftsAllChartsEqClassSum.lean#L119-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaLiftsAllChartsEqClassSum.lean#L119-L151

import Mathlib
import Definitions.hex_6c.hex_af.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnFramesRdApply
import Definitions.hex_ad.hex_57.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TailRd
import Definitions.hex_00.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockSubstitutionIdentities
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsCompactGinfCOfOntoUni
import Definitions.hex_e5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameValuesPolynomialDetStableHomogeneous
import Definitions.hex_f4.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeesawScalarFormsLawsOnClassDataStatement
import Definitions.hex_f6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteElementsActFockVectorsThroughDatumStatement
import Definitions.hex_58.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftsAllChartsEqClassSum
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_b2.hex_db.Thm_GlobalTheory_Core_Rk_MITower_ker
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.KJInf Formalism.L2.Forms GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.LiftSum
variable {D : D7}
variable {c : Comm D} {ρ : RealD c} {t : Tup c} {A : ClsK ρ t}

theorem GlobalTheory.SeeSaw.LiftSum.integrand_eq (hρ : ρ.Is) (hA : A.Is) {j : ℕ} (hj : j + 1 ≤ D.R.m) (hab : ρ.N j ≤ ρ.N (j + 1)) {ψ} (hψ : ψ ∈ t.Ram j)
    (α γ a a' y P) (F : PY D.what₂.Tau (ρ.N j))
    (hF : ∀ z, A.val j α ψ a z = GlobalTheory.KJInf.evalAt z.1 F * ∏ τ, (z.1 τ).det ^ (-ρ.sS j τ))
    (k : GinfC (c.X j)) (k' : GinfC (c.X (j + 1))) :
    (volLev (c.x j).vol (A.U j α) : ℂ) *
      (t.kom j (A.h j α a * k.1, A.h (j + 1) γ a' * k'.1) ((t.ker j α γ).pt c.ψ c.θ (c.x j) (c.x (j + 1)) P) 0 *
        t.rd j α ψ y (A.h j α a * k.1)) =
    (t.cK j * (∏ τ, (ρ.r (j + 1) hj k'.1 τ).det ^ (-ρ.sD j τ)) * ∏ τ, ((ρ.fr j y).1 τ).det ^ (-ρ.sS j τ)) *
      (formAt (A.abelian₂ j α γ a a') (ρ.sc j) (ρ.r (j + 1) hj k'.1)
        (mvZ (fun τ => (ρ.r j (Nat.le_of_succ_le hj) k.1 τ)⁻¹) (fun _ => 1)
          (castP (ρ.hN j (Nat.le_of_succ_le hj)) (ρ.hN (j + 1) hj) P)) *
        GlobalTheory.KJInf.evalAt (fun τ => ρ.r j (Nat.le_of_succ_le hj) k.1 τ * (ρ.fr j y).1 τ) F) := by sorry
