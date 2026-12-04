-- Prove2me | Theorems.hex_bf.hex_20.Thm_Formalism_L2_SG_Pf_AllRowsPCount_res_mul
-- name    : Formalism.L2.SG.Pf.AllRowsPCount.res_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:45:37.046913+00:00
-- url     : https://prove2.me/theorems/bf20719f-403b-5894-b0d6-f6ed4d09acaf
-- title:
--   All Rows PCount: res mul
-- statement:
--   The All Rows PCount construction uses the res mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsPCount.lean#L63-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsPCount.lean#L63-L70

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
variable {G : Type} [Group G] [Fintype G] [DecidableEq G] (H : Subgroup G) [Fintype H]
variable {H}

theorem Formalism.L2.SG.Pf.AllRowsPCount.res_mul (A B : MonoidAlgebra ℂ G) (hA : ∀ γ, A.coeff γ ≠ 0 → γ ∈ H) (h : H) :
    (A * B).coeff (h : G) = (res H A * res H B).coeff h := by sorry
