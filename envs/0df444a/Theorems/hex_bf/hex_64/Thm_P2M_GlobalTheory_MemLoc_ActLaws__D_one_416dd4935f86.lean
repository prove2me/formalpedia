-- Prove2me | Theorems.hex_bf.hex_64.Thm_P2M_GlobalTheory_MemLoc_ActLaws__D_one_416dd4935f86
-- name    : P2M_GlobalTheory_MemLoc_ActLaws__D_one_416dd4935f86
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:31:48.979015+00:00
-- url     : https://prove2.me/theorems/bf649057-077e-5a82-92d6-421dccc71726
-- title:
--   P2 M Global Theory Mem Loc Act Laws  D one 416dd4935f86: P2 M Global Theory Mem Loc Act Laws  D one 416dd4935f86
-- statement:
--   The P2 M Global Theory Mem Loc Act Laws  D one 416dd4935f86 construction uses the P2 M Global Theory Mem Loc Act Laws  D one 416dd4935f86 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodRingsGaloisActionLawsFrobeniusComm.lean#L187-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodRingsGaloisActionLawsFrobeniusComm.lean#L187-L190

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_a3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRingsGaloisActionLawsFrobeniusComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.ActLaws
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_MemLoc_ActLaws__D_one_416dd4935f86 (x : Per.BdR l) : Per.σD 1 x = x := by sorry

alias «GlobalTheory».«MemLoc».«ActLaws».«σD_one» := P2M_GlobalTheory_MemLoc_ActLaws__D_one_416dd4935f86
