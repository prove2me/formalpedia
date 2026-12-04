-- Prove2me | Theorems.hex_99.hex_3c.Thm_GlobalTheory_RowVand_vand_inner_le
-- name    : GlobalTheory.RowVand.vand_inner_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:23:21.765895+00:00
-- url     : https://prove2.me/theorems/993c89d9-bc19-51f2-8763-c42b2e9df360
-- title:
--   Row Vand: vand inner le
-- statement:
--   The Row Vand construction uses the vand inner le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FirstVandermondeNodeLargeOfSmallThreshold.lean#L54-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FirstVandermondeNodeLargeOfSmallThreshold.lean#L54-L136

import Mathlib
import Definitions.hex_44.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypFam
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstVandermondeNodeLargeOfSmallThreshold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open GlobalTheory GlobalTheory.RowVand
open Formalism.FourierDecayAlt Finset

theorem GlobalTheory.RowVand.vand_inner_le (c : Sz.Cfg) (hc : c.Ok) (hs : c.vth ≤ 1 / 10) (de : ℕ → ℝ) (hw : Sz.IsWord c.k de)
    (hpos : 0 ≤ Sz.Vand (c.k - 2) (fun i => c.u de (i + 1))) :
    Sz.Vand (c.k - 2) (fun i => c.u de (i + 1)) ≤ Sz.Vand c.k (c.u de) := by sorry
