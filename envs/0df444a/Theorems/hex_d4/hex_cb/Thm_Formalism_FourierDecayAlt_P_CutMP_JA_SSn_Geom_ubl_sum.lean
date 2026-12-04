-- Prove2me | Theorems.hex_d4.hex_cb.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_ubl_sum
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.ubl_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:09:18.984155+00:00
-- url     : https://prove2.me/theorems/d4cb201e-8e61-5ff3-9713-6930fac6e19f
-- title:
--   Geom: ubl sum
-- statement:
--   The Geom construction uses the ubl sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnGeomUBLTools.lean#L53-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnGeomUBLTools.lean#L53-L64

import Definitions.hex_8c.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomInvSqrt
import Definitions.hex_e4.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SeminormCompletion
import Definitions.hex_5c.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBLTools
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH Formalism.FourierDecayAlt.P.AdmissibleLieWords
open scoped ContDiff Matrix
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.ubl_sum {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set (Mat k r)} (hSG : S ⊆ GV k r)
    (s : Finset ι) {f : ι → Mat k r → E} {n e γ : ℕ} (h : ∀ i ∈ s, UBL (f i) S n e γ) :
    UBL (fun g => ∑ i ∈ s, f i g) S n e γ := by sorry
