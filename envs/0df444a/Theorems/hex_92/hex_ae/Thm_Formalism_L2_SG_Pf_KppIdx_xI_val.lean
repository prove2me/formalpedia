-- Prove2me | Theorems.hex_92.hex_ae.Thm_Formalism_L2_SG_Pf_KppIdx_xI_val
-- name    : Formalism.L2.SG.Pf.KppIdx.xI_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:07:29.12697+00:00
-- url     : https://prove2.me/theorems/92aec968-ebb2-5a5c-b4df-14bbec795e01
-- title:
--   Kpp Idx: x I val
-- statement:
--   The Kpp Idx construction uses the x I val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppIdx.lean#L30-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppIdx.lean#L30-L30

import Mathlib
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
import Definitions.hex_5b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KppIdx
open Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.Pf.AllRowsKpp
variable {s kk r : ℕ}

theorem Formalism.L2.SG.Pf.KppIdx.xI_val (hr : r = kk + 2 * s + 1) (a : Fin s) : (xI hr a).1 = a.1 := by sorry

attribute [defeq] Formalism.L2.SG.Pf.KppIdx.xI_val
