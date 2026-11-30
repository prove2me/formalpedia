-- Prove2me | Theorems.hex_4e.hex_87.Thm_Formalism_FourierDecayAlt_P_PBC_mean_split
-- name    : Formalism.FourierDecayAlt.P.PBC.mean_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:52:08.17105+00:00
-- url     : https://prove2.me/theorems/4e87cfd9-731d-5586-977e-51a08945d5a2
-- title:
--   PBC: mean split
-- statement:
--   The PBC construction uses the mean split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCSplit.lean#L136-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCSplit.lean#L136-L166

import Definitions.hex_a5.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCLim
import Definitions.hex_39.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder Matrix
noncomputable section
open Classical
variable {H : Type} {f : ℕ}
variable {Y : Finset H} {U P Q : Fin f → H × ℂ → H × ℂ → ℂ} {hat : Fin f → ℂ → H → H → ℂ}
variable (Λ : AddSubgroup (crystallineComparison.V f)) (LIM : (Λ → ℂ) → ℂ)

theorem Formalism.FourierDecayAlt.P.PBC.mean_split (hG : GermData Y U P Q hat) (κ : H → H → ℂ) (hκ : TB.PSDOn Y κ) (hL : crystallineComparison.IsMeanInf Λ LIM)
    (σ : crystallineComparison.V f) :
    LIM (fun x : Λ => phiG Y κ U (x : crystallineComparison.V f) ((x : crystallineComparison.V f) + σ)) = Hh Y κ hat σ + A0 Λ LIM Y κ U P Q σ := by sorry
