-- Prove2me | Theorems.hex_bb.hex_20.Thm_Formalism_FourierDecayAlt_P_CutBP2_V_fpmSh
-- name    : Formalism.FourierDecayAlt.P.CutBP2.V_fpmSh
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:09:50.121141+00:00
-- url     : https://prove2.me/theorems/bb2091e8-2147-5c60-9395-cbe9c71cda68
-- title:
--   Cut BP2: V fpm Sh
-- statement:
--   The Cut BP2 construction uses the V fpm Sh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormaliserAcrossPlaces.lean#L65-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormaliserAcrossPlaces.lean#L65-L77

import Definitions.hex_00.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqLeShifted
import Definitions.hex_04.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularityAtPlaceOfSubadditive
import Definitions.hex_f1.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormaliserAcrossPlaces
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_3b.hex_27.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP2
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TBB Formalism.QuantumDeterminants MeasureTheory
noncomputable section
variable {P : M.Par} {Wp Wq Wq' : Type}
  [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  [NormedAddCommGroup Wq'] [InnerProductSpace ℂ Wq'] [FiniteDimensional ℂ Wq']
  {u u' : ℕ → ℝ}

theorem Formalism.FourierDecayAlt.P.CutBP2.V_fpmSh (p : KB.Pl P Wp Wq) (q : KB.Pl (shP P u u') Wp Wq') (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp))
    (A : B.Mat P.k P.r → (Wq' →L[ℂ] Wq)) (APt : C.LPt → (Wq' →L[ℂ] Wq)) (p₀ : ℕ)
    (hz : q.T.base.z = p.T.base.z) (hz' : q.T.base.z' = p.T.base.z') {γ : C.LPt}
    (hγ : D.IsLocPt γ (P.r + 1)) (hG : 0 < Gp p γ)
    (hA : q.V (fun g => (f g).comp (A g)) γ = (p.V f γ).comp (APt γ)) :
    q.V (fpmSh (P := P) q f A p₀) γ = ((Gp p γ ^ p₀ : ℝ) : ℂ) • (p.V f γ).comp (APt γ) := by sorry
