-- Prove2me | Theorems.hex_81.hex_ba.Thm_Formalism_L2_SG_Pf_AllRowsKpp_card_conj
-- name    : Formalism.L2.SG.Pf.AllRowsKpp.card_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:00:50.393716+00:00
-- url     : https://prove2.me/theorems/81ba1526-3a30-52ff-a9a1-28387ab02ce4
-- title:
--   All Rows Kpp: card conj
-- statement:
--   The All Rows Kpp construction uses the card conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsKpp.lean#L94-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsKpp.lean#L94-L103

import Mathlib
import Definitions.hex_16.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsFin
import Definitions.hex_cc.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarIdxPf
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
import Theorems.hex_4f.hex_bd.Thm_MassDataIdxSteps_card_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsKpp
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsRhoX
  Formalism.L2.SG.Pf.AllRowsFin
variable {D : D7}

theorem Formalism.L2.SG.Pf.AllRowsKpp.card_conj (kv : Σ k : Fin 2, D.nd.PlG k) (Q : GL (Fin D.R.r) (ZMod (D.host.g kv.1))) :
    Nat.card {M : GL (Fin D.R.r) (ZMod (D.host.g kv.1)) //
      JPred D.R.k (D.R.m / 2 - 1) ((Q⁻¹ * M * Q : GL (Fin D.R.r) (ZMod (D.host.g kv.1))) :
        Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1)))} = cJ D (D.host.g kv.1) := by sorry
