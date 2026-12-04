-- Prove2me | Theorems.hex_bb.hex_e9.Thm_Formalism_FourierDecayAlt_P_CutSE_hsInner_hasFDerivAt
-- name    : Formalism.FourierDecayAlt.P.CutSE.hsInner_hasFDerivAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:31:20.038485+00:00
-- url     : https://prove2.me/theorems/bbe9281c-eede-5290-a746-3108c2956dce
-- title:
--   Cut SE: hs Inner has FDeriv At
-- statement:
--   The Cut SE construction uses the hs Inner has FDeriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEPairAtDeriv.lean#L181-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEPairAtDeriv.lean#L181-L193

import Definitions.hex_df.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSELeib
import Definitions.hex_ec.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEPairAtDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P.CutSE.hsInner_hasFDerivAt {φ ψ : ℂ → (Wq →L[ℂ] Wp)} {a1 b1 a2 b2 : Wq →L[ℂ] Wp} {s : ℂ}
    (hφ : HasFDerivAt φ (dSl a1 b1) s) (hψ : HasFDerivAt ψ (dSl a2 b2) s) :
    HasFDerivAt (fun s => B.hsInner (φ s) (ψ s))
      (wl (B.hsInner a1 (ψ s) + B.hsInner (φ s) b2) (B.hsInner b1 (ψ s) + B.hsInner (φ s) a2)) s := by sorry
