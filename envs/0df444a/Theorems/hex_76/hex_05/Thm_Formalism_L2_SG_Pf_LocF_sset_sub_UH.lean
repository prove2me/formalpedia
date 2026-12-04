-- Prove2me | Theorems.hex_76.hex_05.Thm_Formalism_L2_SG_Pf_LocF_sset_sub_UH
-- name    : Formalism.L2.SG.Pf.LocF.sset_sub_UH
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:01:08.356372+00:00
-- url     : https://prove2.me/theorems/760510d9-50cc-59a2-a0e9-35ac53dc5a24
-- title:
--   Loc F: sset sub UH
-- statement:
--   The Loc F construction uses the sset sub UH property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocalL2AllOfDictionary.lean#L244-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocalL2AllOfDictionary.lean#L244-L252

import Mathlib
import Definitions.hex_c1.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorCR
import Definitions.hex_d5.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalL2AllOfDictionary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open scoped InnerProductSpace ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocF
open Classical Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf.WuDec
variable {D : D7} {X : HidaSetting D} {θ : ℝ}

theorem Formalism.L2.SG.Pf.LocF.sset_sub_UH {k r : ℕ} (z : Fin (2 * r + k + 1) → ℂ) :
    Formalism.QuantumDeterminants.Sset k r z ⊆ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r) := by sorry
