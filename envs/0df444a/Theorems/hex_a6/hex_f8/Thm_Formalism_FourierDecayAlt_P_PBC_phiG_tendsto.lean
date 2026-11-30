-- Prove2me | Theorems.hex_a6.hex_f8.Thm_Formalism_FourierDecayAlt_P_PBC_phiG_tendsto
-- name    : Formalism.FourierDecayAlt.P.PBC.phiG_tendsto
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:31:13.387906+00:00
-- url     : https://prove2.me/theorems/a6f8f6e4-4e47-52e3-a18b-c783e61e8969
-- title:
--   PBC: phi G tendsto
-- statement:
--   The PBC construction uses the phi G tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCLim.lean#L42-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCLim.lean#L42-L54

import Definitions.hex_42.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCMean
import Definitions.hex_a5.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCLim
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
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {H : Type} {f : ℕ}

theorem Formalism.FourierDecayAlt.P.PBC.phiG_tendsto (Y : Finset H) (κ : H → H → ℂ) (K : Fin f → H × ℂ → H × ℂ → ℂ)
    (hat : Fin f → ℂ → H → H → ℂ)
    (hlim : ∀ v, ∀ h ∈ Y, ∀ h' ∈ Y, ∀ σ : ℂ,
      Tendsto (fun x => K v (h, x) (h', x + σ)) (cocompact ℂ) (𝓝 (hat v σ h h'))) (σ : crystallineComparison.V f) :
    Tendsto (fun x => phiG Y κ K x (x + σ)) (crystallineComparison.atInfAll f) (𝓝 (Hh Y κ hat σ)) := by sorry
