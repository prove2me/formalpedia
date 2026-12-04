-- Prove2me | Theorems.hex_b0.hex_96.Thm_GlobalTheory_DsigSize_dsigHC
-- name    : GlobalTheory.DsigSize.dsigHC
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:43:55.27349+00:00
-- url     : https://prove2.me/theorems/b0962917-9672-50ef-b3ac-39695acfa34f
-- title:
--   Dsig Size: dsig HC
-- statement:
--   The Dsig Size construction uses the dsig HC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ThrEAddOneLt.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ThrEAddOneLt.lean#L38-L41

import Mathlib
import Definitions.hex_00.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypFD
import Definitions.hex_32.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormalDegreeEqHarishChandraOfGap
import Definitions.hex_4f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThrEAddOneLt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open GlobalTheory GlobalTheory.DsigSize

theorem GlobalTheory.DsigSize.dsigHC : Formalism.L2.SG.Pf.SzHypFD.DsigHC := by sorry
