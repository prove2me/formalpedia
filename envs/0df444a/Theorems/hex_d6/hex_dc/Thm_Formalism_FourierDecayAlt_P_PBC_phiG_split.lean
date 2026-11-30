-- Prove2me | Theorems.hex_d6.hex_dc.Thm_Formalism_FourierDecayAlt_P_PBC_phiG_split
-- name    : Formalism.FourierDecayAlt.P.PBC.phiG_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:19:44.158763+00:00
-- url     : https://prove2.me/theorems/d6dc4b36-8e40-5988-a50b-cb4864127929
-- title:
--   PBC: phi G split
-- statement:
--   The PBC construction uses the phi G split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCMean.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCMean.lean#L20-L28

import Definitions.hex_9f.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCGlob
import Definitions.hex_42.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCMean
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

theorem Formalism.FourierDecayAlt.P.PBC.phiG_split (Y : Finset H) (κ : H → H → ℂ) (U P Q : Fin f → H × ℂ → H × ℂ → ℂ) (x x' : crystallineComparison.V f) :
    phiG Y κ U x x' = phiRG Y κ U P Q x x' + phiG Y κ P x x' + conj (phiG Y κ P x' x) - phiG Y κ Q x x' := by sorry
