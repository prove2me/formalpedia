-- Prove2me | Theorems.hex_93.hex_06.Thm_GlobalTheory_UnfoldLoss_LatVol_varLat_eq_pi
-- name    : GlobalTheory.UnfoldLoss.LatVol.varLat_eq_pi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T22:33:58.141791+00:00
-- url     : https://prove2.me/theorems/9306b459-db29-48d9-8fa6-b029ce7ab3d6
-- title:
--   Lat Vol: var Lat eq pi
-- statement:
--   The Lat Vol construction uses the var Lat eq pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VariablesUniformizerPowerLatticeBasisOpenVolume.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VariablesUniformizerPowerLatticeBasisOpenVolume.lean#L11-L14

import Mathlib
import Definitions.hex_9a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemVarLat
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_a3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VariablesUniformizerPowerLatticeBasisOpenVolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.FunObj GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.UnfoldLoss
open GlobalTheory GlobalTheory.UnfoldLoss GlobalTheory.UnfoldLoss.LatVol
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.UnfoldLoss.LatVol.varLat_eq_pi (G : Grid k) (ϖ : kˣ) (n : ℕ) :
    (varLat G ϖ n : Set (Vars G)) = Set.univ.pi fun _ => Set.univ.pi fun _ => cball (ϖ ^ n) := by sorry
