-- Prove2me | Theorems.hex_75.hex_04.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_phi_mem_FFl
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.phi_mem_FFl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:44:09.73815+00:00
-- url     : https://prove2.me/theorems/750443ef-f9f8-5fa7-9b2f-aa9d922e856d
-- title:
--   JA: phi mem FFl
-- statement:
--   The JA construction uses the phi mem FFl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPhi.lean#L27-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPhi.lean#L27-L62

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_4e.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCutTr
import Definitions.hex_b7.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutRegFF
import Definitions.hex_32.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPhi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutMP.JA.phi_mem_FFl (Bs : B.RealPlaceData k r Wp Wq) {φ : ℝ → ℝ} (hφ : LE.SmoothLog φ)
    {Dm : Set (Q.Mx k r)} (hD : ∀ g ∈ Dm, 0 < Gf k r Bs.z Bs.z' g) {J : Q.Mx k r → (Wq →L[ℂ] Wp)}
    (hJ : J ∈ Q.FFl k r Bs.z Bs.z' Bs.π Bs.π' 0 Dm) :
    (fun g => ((φ (Gf k r Bs.z Bs.z' g) : ℝ) : ℂ) • J g) ∈ Q.FFl k r Bs.z Bs.z' Bs.π Bs.π' 0 Dm := by sorry
