-- Prove2me | Theorems.hex_7d.hex_b3.Thm_Formalism_FourierDecayAlt_P_CutBP_TNM_tc_capRep_conj
-- name    : Formalism.FourierDecayAlt.P.CutBP.TNM.tc_capRep_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:53:32.515605+00:00
-- url     : https://prove2.me/theorems/7db3e66d-12ac-56da-904e-99d8faf61043
-- title:
--   TNM: tc cap Rep conj
-- statement:
--   The TNM construction uses the tc cap Rep conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/cut_TypeNormMeas_TC.lean#L72-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/cut_TypeNormMeas_TC.lean#L72-L87

import Definitions.hex_aa.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeas
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_a7.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_TC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.TNM
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Matrix
noncomputable section
variable {k r : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {z : Fin (2 * r + k + 1) → ℂ} {π : B.Mat k r → (W →L[ℂ] W)}

theorem Formalism.FourierDecayAlt.P.CutBP.TNM.tc_capRep_conj (hπ : IsCRepOn (UWset k r z) π) (hc : ContinuousOn π (UWset k r z)) {g : B.Mat k r}
    (hg : g ∈ UWset k r z) {m : ℕ} {Bs : Fin m → Fin (2 * r + k + 1) → ℂ} (hB : Q.IsFrameOf k r [z] Bs)
    (w : ℂ) (v : W) :
    Q.capRep k r π (fun a => g *ᵥ Bs a) w (π g v) = π g (Q.capRep k r π Bs w v) := by sorry
