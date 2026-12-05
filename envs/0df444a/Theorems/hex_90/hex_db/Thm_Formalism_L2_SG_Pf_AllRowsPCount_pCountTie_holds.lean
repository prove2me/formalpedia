-- Prove2me | Theorems.hex_90.hex_db.Thm_Formalism_L2_SG_Pf_AllRowsPCount_pCountTie_holds
-- name    : Formalism.L2.SG.Pf.AllRowsPCount.pCountTie_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:55:54.966055+00:00
-- url     : https://prove2.me/theorems/90dbebaa-157a-5af0-8040-fe1868b4cde4
-- title:
--   All Rows PCount: p Count Tie holds
-- statement:
--   The All Rows PCount construction uses the p Count Tie holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsPCount.lean#L699-L702
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsPCount.lean#L699-L702

import Mathlib
import Definitions.hex_ce.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsLab
import Definitions.hex_c9.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsPCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsPCount
open Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
variable {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)

theorem Formalism.L2.SG.Pf.AllRowsPCount.pCountTie_holds (ψ₀ : ∀ k : Fin 2, AddChar (ZMod (D.host.g k)) ℂ) (hψ₀ : ∀ k, ψ₀ k ≠ 1)
    (hL : Formalism.L2.SG.AllRowsOf.RowsLab X) :
    Formalism.MainNotions.N.CylinderCountFamily.PCountTie D (Formalism.L2.SG.Pf.AllRowsClosed.allRowsOfL X ψ₀ hψ₀ hL).toAt := by sorry
