-- Prove2me | Theorems.hex_d0.hex_98.Thm_Formalism_FourierDecayAlt_P_PBN_MC_torus_step
-- name    : Formalism.FourierDecayAlt.P.PBN.MC.torus_step
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:53:31.14319+00:00
-- url     : https://prove2.me/theorems/d098ff0d-b044-5b64-bb4e-68a5ff34cec0
-- title:
--   MC: torus step
-- statement:
--   The MC construction uses the torus step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QminorZero.lean#L18-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QminorZero.lean#L18-L47

import Definitions.hex_62.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RootVectorActionCutoff
import Definitions.hex_ce.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResGContDiffAt
import Definitions.hex_e9.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialRaisingTopOfParts
import Definitions.hex_43.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QminorZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBN Formalism.FourierDecayAlt.P.PBN.MC
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.Qx2
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set (Mx k r)} (hD : IsOpen D)
  (v₀ : VS k r 0 D E) (g₀ : Mx k r) (y : ℂ)

theorem Formalism.FourierDecayAlt.P.PBN.MC.torus_step (hTC : TorusCell) (hGP : GaugeP) (hg₀ : g₀ ∈ Glev k r (Fin.last r))
    (hcell : ∀ c ∈ OmX r, wCell k r (Fin.last r) c * g₀ ∈ Glev k r 0 ∩ D)
    (hdiff : ∀ x : SA E hD, ∀ c ∈ OmX r,
      DifferentiableAt ℝ (fun c' => ((x : Module.End ℂ (VS k r 0 D E)) v₀ : Mx k r → E) (wCell k r (Fin.last r) c' * g₀)) c)
    (l : Fin r) (x : SA E hD) (c : Fin r → ℂ) (hc : c ∈ OmX r) :
    Q.resG k r (Fin.last r) (((Tm (EA hD) ((y + ((2 * r + k : ℕ) : ℂ) / 2) - ((l : ℕ) : ℂ)) (eI k r l) (eI k r l) * x :
        SA E hD) : Module.End ℂ (VS k r 0 D E)) v₀ : Mx k r → E) c g₀ =
      y • Q.resG k r (Fin.last r) (((x : Module.End ℂ (VS k r 0 D E)) v₀ : Mx k r → E)) c g₀ +
        pOp l (fun c' => Q.resG k r (Fin.last r) (((x : Module.End ℂ (VS k r 0 D E)) v₀ : Mx k r → E)) c' g₀) c := by sorry
