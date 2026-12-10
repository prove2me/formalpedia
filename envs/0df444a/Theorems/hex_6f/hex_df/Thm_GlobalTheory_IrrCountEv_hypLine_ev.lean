-- Prove2me | Theorems.hex_6f.hex_df.Thm_GlobalTheory_IrrCountEv_hypLine_ev
-- name    : GlobalTheory.IrrCountEv.hypLine_ev
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T05:17:08.206171+00:00
-- url     : https://prove2.me/theorems/6fdf5487-a9cb-5d06-a591-d46ffb255878
-- title:
--   Irr Count Ev: hyp Line ev
-- statement:
--   The Irr Count Ev construction uses the hyp Line ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CountClausesClosed.lean#L27-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CountClausesClosed.lean#L27-L54

import Mathlib
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_0a.hex_cc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_CountT
import Definitions.hex_2a.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ResidEvFree
import Definitions.hex_e3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountParameterConditionsOfSizeHypothesesStatement
import Definitions.hex_b8.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountClausesClosed
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
noncomputable section
open GlobalTheory GlobalTheory.IrrCountEv
variable {eps : ℝ} (Fm : FamP eps)

theorem GlobalTheory.IrrCountEv.hypLine_ev (hR : ResidualStandingConditions Fm) : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
    Fm.x1 < x ∧ ArithmeticConditionsOfDatum (Fm.D x i) ∧
      StandingHypotheses (Fm.D x i) (Fm.L x i) Fm.CkLow (sCl Fm) (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu := by sorry
