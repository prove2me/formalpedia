-- Prove2me | Theorems.hex_7a.hex_b6.Thm_Formalism_FourierDecayAlt_P_PBC_Fz_nonneg
-- name    : Formalism.FourierDecayAlt.P.PBC.Fz_nonneg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:59:01.56916+00:00
-- url     : https://prove2.me/theorems/7ab6ce31-bb30-5c46-a2cc-2a2200fb58ec
-- title:
--   PBC: Fz nonneg
-- statement:
--   The PBC construction uses the Fz nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCHerg.lean#L22-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCHerg.lean#L22-L38

import Definitions.hex_39.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCSplit
import Definitions.hex_71.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCHerg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {H : Type} {f : ℕ}

theorem Formalism.FourierDecayAlt.P.PBC.Fz_nonneg (Y : Finset H) (κ : H → H → ℂ) (hκ : TB.PSDOn Y κ) (D : Fin f → H → H → ℂ → ℂ)
    (hD : ∀ v (z : ℂ), z ≠ 0 → TB.PSDOn Y (fun h h' => D v h h' z)) (z : crystallineComparison.V f) (hz : Good z) :
    0 ≤ Fz Y κ D z := by sorry
