-- Prove2me | Theorems.hex_af.hex_51.Thm_GlobalTheory_BK_PhiMod_conn_smul
-- name    : GlobalTheory.BK.PhiMod.conn_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T16:42:25.280558+00:00
-- url     : https://prove2.me/theorems/af517f15-d5a0-4fa0-9a2e-6d61b5abf8f0
-- title:
--   Phi Mod: conn smul
-- statement:
--   The Phi Mod construction uses the conn smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ConnPhiExtensionGeneratorEqZeta.lean#L341-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ConnPhiExtensionGeneratorEqZeta.lean#L341-L342

import Mathlib
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesVecReduceModUMulVec
import Definitions.hex_d5.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConnPhiExtensionGeneratorEqZeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries Filter Topology Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fact l.Prime]
open GlobalTheory.BK.PhiMod
variable (P : PhiMod O K l e a ι)

theorem GlobalTheory.BK.PhiMod.conn_smul (f : K⟦X⟧) (v : Vec K a ι) : P.conn (f • v) = N K f • v + f • P.conn v := by sorry
