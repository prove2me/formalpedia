-- Prove2me | Theorems.hex_91.hex_96.Thm_GlobalTheory_DownMemRoad_main
-- name    : GlobalTheory.DownMemRoad.main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:31:57.635488+00:00
-- url     : https://prove2.me/theorems/9196536d-31ea-5789-a1c9-c81a1b837822
-- title:
--   Down Mem Road: main
-- statement:
--   The Down Mem Road construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemBiSupOfOrthogonal.lean#L86-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemBiSupOfOrthogonal.lean#L86-L91

import Mathlib
import Definitions.hex_42.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeSplitOne
import Definitions.hex_25.hex_d1.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ThetaEigenspaceMapping
import Definitions.hex_95.hex_7f.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ThetaLiftOfEachRow
import Definitions.hex_32.hex_ce.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InternalDirectSumOfParts
import Definitions.hex_af.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsoLocAppendSingleton
import Definitions.hex_e2.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemBiSupOfOrthogonal
import Theorems.hex_ed.hex_7f.Thm_GlobalTheory_ParUpRoad_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DownMemRoad
open Formalism.BasicNotions Formalism.MainNotions.N GlobalTheory.ThetaExh GlobalTheory.IndefiniteRowSideFullHecke.ThetaEigenspaceMapping GlobalTheory.IndefiniteRowSideFullHecke.ThetaLiftOfEachComponent GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)

theorem GlobalTheory.DownMemRoad.main : ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (N : NData R H what₂) (A : NAut N),
    EachRowHasThetaLift N A → PartsSum R what₂.Mj what₂.isot → (∀ i, PartOrth N i) →
      (∀ i, TypeOrth N A i) → (∀ i, SplitLift N A i) → ParamLaws N A → (∀ i, LocOfPt N A i) →
      ThetaPMapsEigenspaceInto N A := by sorry
