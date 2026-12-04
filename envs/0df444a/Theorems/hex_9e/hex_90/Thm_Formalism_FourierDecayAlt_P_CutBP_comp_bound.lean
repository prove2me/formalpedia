-- Prove2me | Theorems.hex_9e.hex_90.Thm_Formalism_FourierDecayAlt_P_CutBP_comp_bound
-- name    : Formalism.FourierDecayAlt.P.CutBP.comp_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:58:27.856411+00:00
-- url     : https://prove2.me/theorems/9e90542b-c8a3-5603-91a0-081d9cd1a85d
-- title:
--   Cut BP: comp bound
-- statement:
--   The Cut BP construction uses the comp bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFOpOKMulGPf.lean#L100-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFOpOKMulGPf.lean#L100-L153

import Definitions.hex_b1.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFOpOKMulG
import Definitions.hex_ad.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomEmpty
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_3c.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFOpOKMulGPf
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_3b.hex_27.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.BetaSesquilinearity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.comp_bound {A Φ : B.Mat k r → ((Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp))}
    (hA : B.CkOn ⊤ (B.GV k r) A) (hΦ : B.CkOn ⊤ (B.GV k r) Φ) (m : ℕ) (Ca Cb κ d : ℝ)
    (hCa : ∀ u w : List (B.Mat k r), (∀ X ∈ u, B.unitLie k r X) → (∀ X ∈ w, B.unitLie k r X) →
      u.length + w.length ≤ m → ∀ g ∈ B.GV k r, ‖B.dLR u w A g‖ ≤ Ca * B.gN g ^ κ)
    (hCb : ∀ u w : List (B.Mat k r), (∀ X ∈ u, B.unitLie k r X) → (∀ X ∈ w, B.unitLie k r X) →
      u.length + w.length ≤ m → ∀ g ∈ B.GV k r, ‖B.dLR u w Φ g‖ ≤ Cb * B.gN g ^ d)
    (u w : List (B.Mat k r)) (hu : ∀ X ∈ u, B.unitLie k r X) (hw : ∀ X ∈ w, B.unitLie k r X)
    (hl : u.length + w.length ≤ m) (g : B.Mat k r) (hg : g ∈ B.GV k r) :
    ‖B.dLR u w (fun x => (A x).comp (Φ x)) g‖ ≤
      2 ^ m * ‖lcomp (Wp := Wp) (Wq := Wq)‖ * max Ca 0 * max Cb 0 * B.gN g ^ (κ + d) := by sorry
