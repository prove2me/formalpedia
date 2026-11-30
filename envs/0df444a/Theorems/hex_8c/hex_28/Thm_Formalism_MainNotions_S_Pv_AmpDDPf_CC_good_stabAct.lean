-- Prove2me | Theorems.hex_8c.hex_28.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_good_stabAct
-- name    : Formalism.MainNotions.S.Pv.AmpDDPf.CC.good_stabAct
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:43:31.440723+00:00
-- url     : https://prove2.me/theorems/8c280617-7206-592c-ba6f-aba619355faa
-- title:
--   CC: good stab Act
-- statement:
--   The CC construction uses the good stab Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CompactCellConvergence/MsetOfClosed.lean#L78-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CompactCellConvergence/MsetOfClosed.lean#L78-L90

import Definitions.hex_b5.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_RStabInv
import Definitions.hex_dd.hex_22.Def_Formalism_PeriodIntegrals_ContinuousExpLie
import Definitions.hex_ac.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_MsetOfClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf Formalism.MainNotions.S.Pv.AmpDDPf.CC
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}

theorem Formalism.MainNotions.S.Pv.AmpDDPf.CC.good_stabAct (L : LocBessel k r) {γ a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (ha : a ∈ RStab k r γ) (x : PairSp k r) : Good L (stabAct γ a x) ↔ Good L x := by sorry
