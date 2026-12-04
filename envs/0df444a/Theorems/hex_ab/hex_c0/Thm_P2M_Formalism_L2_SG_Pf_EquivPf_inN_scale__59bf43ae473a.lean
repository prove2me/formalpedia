-- Prove2me | Theorems.hex_ab.hex_c0.Thm_P2M_Formalism_L2_SG_Pf_EquivPf_inN_scale__59bf43ae473a
-- name    : P2M_Formalism_L2_SG_Pf_EquivPf_inN_scale__59bf43ae473a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:01:36.594375+00:00
-- url     : https://prove2.me/theorems/abc082b9-3d0b-598b-b9a3-c53e3657ecc1
-- title:
--   P2 M Formalism L2 SG Pf Equiv Pf in N scale  59bf43ae473a: P2 M Formalism L2 SG Pf Equiv Pf in N scale  59bf43ae473a
-- statement:
--   The P2 M Formalism L2 SG Pf Equiv Pf in N scale  59bf43ae473a construction uses the P2 M Formalism L2 SG Pf Equiv Pf in N scale  59bf43ae473a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/EquivPf.lean#L139-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/EquivPf.lean#L139-L150

import Mathlib
import Definitions.hex_4f.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorPf
import Definitions.hex_90.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_L2SGPhiOfNeZeroAndLtInfty
import Definitions.hex_28.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EquivPf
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
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf.WFL
open Matrix
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.EquivPf
variable {k r : ℕ}

theorem P2M_Formalism_L2_SG_Pf_EquivPf_inN_scale__59bf43ae473a {n : ℕ} (ε : Fin n → Bool) (e : Fin r → Fin n → ℂ) (c : Fin r → ℂ) (hc : ∀ a, c a ≠ 0)
    (z : Fin n → ℂ) (g : Matrix (Fin n) (Fin n) ℂ) :
    InN ε e z g → InN ε (fun a => c a • e a) z g := by sorry

alias «Formalism».«L2».«SG».«Pf».«EquivPf».«inN_scale'» := P2M_Formalism_L2_SG_Pf_EquivPf_inN_scale__59bf43ae473a
