-- Prove2me | Theorems.hex_d3.hex_ed.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_Desc_famD_FFl
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.Desc.famD_FFl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:33:37.730771+00:00
-- url     : https://prove2.me/theorems/d3edea31-e9cb-5723-a158-c01d73278a0f
-- title:
--   Desc: fam D FFl
-- statement:
--   The Desc construction uses the fam D FFl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASASecDesc.lean#L34-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASASecDesc.lean#L34-L42

import Definitions.hex_ca.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASectionCut
import Definitions.hex_35.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenAdelicUnipotentTimesIntegralOutsideSet
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_4d.hex_58.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASecDesc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA Formalism.FourierDecayAlt.P.CutMP.JA.SA.Desc
open Formalism.FourierDecayAlt.P.Qx4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
  {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.Desc.famD_FFl {z z' : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
    {i : Fin (r + 1)} {D : Set (Mx k r)} (hD : IsOpen D) {Φ : Fn k r (Wq →L[ℂ] Wp)} (hΦ : FamD z z' π π' i D Φ)
    {c : Fin r → ℂ} (hc : c ∈ OmX r) : Φ c ∈ FFl k r z z' π π' i D := by sorry
