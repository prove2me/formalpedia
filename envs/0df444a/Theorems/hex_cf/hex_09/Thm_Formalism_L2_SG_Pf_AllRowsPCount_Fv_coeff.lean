-- Prove2me | Theorems.hex_cf.hex_09.Thm_Formalism_L2_SG_Pf_AllRowsPCount_Fv_coeff
-- name    : Formalism.L2.SG.Pf.AllRowsPCount.Fv_coeff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:57:37.015182+00:00
-- url     : https://prove2.me/theorems/cf09030d-f4bc-598f-84d1-303d3dc39a0a
-- title:
--   All Rows PCount: Fv coeff
-- statement:
--   The All Rows PCount construction uses the Fv coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsPCount.lean#L311-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsPCount.lean#L311-L319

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
open Classical
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsTr Formalism.L2.SG.Pf.AllRowsWt
  Formalism.L2.SG.Pf.AllRowsEtOne Formalism.L2.SG.Pf.AllRowsKpp Formalism.L2.SG.Pf.AllRowsGA
variable {D : D7} (P : G0g D.nd) (ψ : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), AddChar (ZMod (D.host.g kv.1)) ℂ)

theorem Formalism.L2.SG.Pf.AllRowsPCount.Fv_coeff (kv : Σ k : Fin 2, D.nd.PlG k) (g : GL (Fin D.R.r) (ZMod (D.host.g kv.1))) :
    (Fv P ψ kv).coeff g = if PJ D.R.k (D.R.m / 2 - 1) (((P kv)⁻¹ * g * P kv : GL (Fin D.R.r) (ZMod (D.host.g kv.1))) :
        Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1))) then
      (ψ kv (phiJ D.R.k (D.R.m / 2 - 1) (((P kv)⁻¹ * g * P kv : GL (Fin D.R.r) (ZMod (D.host.g kv.1))) :
        Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1)))))⁻¹ / (cJ D (D.host.g kv.1) : ℂ) else 0 := by sorry
