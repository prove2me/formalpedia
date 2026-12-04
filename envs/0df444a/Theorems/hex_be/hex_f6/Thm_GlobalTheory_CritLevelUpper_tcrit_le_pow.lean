-- Prove2me | Theorems.hex_be.hex_f6.Thm_GlobalTheory_CritLevelUpper_tcrit_le_pow
-- name    : GlobalTheory.CritLevelUpper.tcrit_le_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:25:34.391483+00:00
-- url     : https://prove2.me/theorems/bef68d5f-4fa7-53bd-b5df-5eb6f4994c6f
-- title:
--   Crit Level Upper: tcrit le pow
-- statement:
--   The Crit Level Upper construction uses the tcrit le pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CriticalLevelLePowAllPlaces.lean#L57-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CriticalLevelLePowAllPlaces.lean#L57-L129

import Mathlib
import Definitions.hex_44.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypFam
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstVandermondeNodeLargeOfSmallThreshold
import Definitions.hex_25.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CriticalLevelLePowAllPlaces
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open GlobalTheory GlobalTheory.CritLevelUpper

theorem GlobalTheory.CritLevelUpper.tcrit_le_pow : Formalism.L2.SG.Pf.SzHypFD.DsigHC → ∀ (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 : ℝ), Ties D → Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0 → 40 ≤ Cl → ∀ u τ, Tcrit D u τ ≤ large₂.sc.b ^ ((4 * Cg + 12) * (D.R.m : ℝ)) := by sorry
