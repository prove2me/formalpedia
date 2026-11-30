-- Prove2me | Theorems.hex_4f.hex_8f.Thm_PI_AmpRelAtPt_ell_eq
-- name    : PI.AmpRelAtPt.ell_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:29:52.845378+00:00
-- url     : https://prove2.me/theorems/4f8f3050-dea1-5851-a348-3930ab48d044
-- title:
--   Amp Rel At Pt: ell eq
-- statement:
--   The Amp Rel At Pt construction uses the ell eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/AmpRelAtPt.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/AmpRelAtPt.lean#L12-L23

import Definitions.hex_11.hex_fd.Def_Formalism_PeriodIntegrals_AmpRoot
import Definitions.hex_a4.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_NegOnePowMulSelf
import Definitions.hex_23.hex_57.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpRelAtPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.AmpRelAtPt
open Formalism.QuantumDeterminants Formalism.MainNotions.S

theorem PI.AmpRelAtPt.ell_eq {k r : ℕ} (z : Fin (2 * r + k + 1) → ℂ) (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    ell k r z g = ∑ a : Fin r, flagMat k r z g a.castSucc a.succ := by sorry
