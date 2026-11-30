-- Prove2me | Theorems.hex_c8.hex_ad.Thm_GlobalTheory_BundleIsoGlue_continuous_per
-- name    : GlobalTheory.BundleIsoGlue.continuous_per
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:01:35.040276+00:00
-- url     : https://prove2.me/theorems/c8adc223-b306-400c-8a5d-0d755b38e58a
-- title:
--   Bundle Iso Glue: continuous per
-- statement:
--   The Bundle Iso Glue construction uses the continuous per property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BundleIsomorphismLocalToGlobal.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BundleIsomorphismLocalToGlobal.lean#L23-L25

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_ac.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EntireApplyEqOfPeriodicOfSpanReal
import Definitions.hex_b1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormKernelHorizontal
import Definitions.hex_7b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleIsomorphismLocalToGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.BundleIsoGlue
variable {g : ℕ}

theorem GlobalTheory.BundleIsoGlue.continuous_per (τ : Matrix (Fin g) (Fin g) ℂ) : Continuous (per τ) := by sorry
