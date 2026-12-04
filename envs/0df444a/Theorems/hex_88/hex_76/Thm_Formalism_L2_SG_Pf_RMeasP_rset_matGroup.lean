-- Prove2me | Theorems.hex_88.hex_76.Thm_Formalism_L2_SG_Pf_RMeasP_rset_matGroup
-- name    : Formalism.L2.SG.Pf.RMeasP.rset_matGroup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:52:29.349341+00:00
-- url     : https://prove2.me/theorems/88760f11-cedf-5f67-94ef-36c6e6374070
-- title:
--   RMeas P: rset mat Group
-- statement:
--   The RMeas P construction uses the rset mat Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/RMeasP.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/RMeasP.lean#L14-L22

import Mathlib
import Definitions.hex_b3.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RootHaarLoc
import Definitions.hex_95.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RelPtR
import Definitions.hex_0f.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_QuotMeasExists
import Definitions.hex_39.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RMeasP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RMeasP

theorem Formalism.L2.SG.Pf.RMeasP.rset_matGroup {k r : ℕ} {g₀ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hu : IsUnit g₀.det) :
    PI.IsMatGroup (Formalism.MainNotions.S.Rset k r g₀) := by sorry
