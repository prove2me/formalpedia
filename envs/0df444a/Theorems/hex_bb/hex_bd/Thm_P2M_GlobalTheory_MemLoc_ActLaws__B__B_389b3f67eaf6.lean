-- Prove2me | Theorems.hex_bb.hex_bd.Thm_P2M_GlobalTheory_MemLoc_ActLaws__B__B_389b3f67eaf6
-- name    : P2M_GlobalTheory_MemLoc_ActLaws__B__B_389b3f67eaf6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:32:03.272313+00:00
-- url     : https://prove2.me/theorems/bbbdac96-e02d-5498-8b24-58223361c4c1
-- title:
--   P2 M Global Theory Mem Loc Act Laws  B  B 389b3f67eaf6: P2 M Global Theory Mem Loc Act Laws  B  B 389b3f67eaf6
-- statement:
--   The P2 M Global Theory Mem Loc Act Laws  B  B 389b3f67eaf6 construction uses the P2 M Global Theory Mem Loc Act Laws  B  B 389b3f67eaf6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodRingsGaloisActionLawsFrobeniusComm.lean#L214-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodRingsGaloisActionLawsFrobeniusComm.lean#L214-L217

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

theorem P2M_GlobalTheory_MemLoc_ActLaws__B__B_389b3f67eaf6 (g : Per.Gq l) (x : Per.Bcris l) : Per.φB l (Per.σB g x) = Per.σB g (Per.φB l x) := by sorry

alias «GlobalTheory».«MemLoc».«ActLaws».«φB_σB» := P2M_GlobalTheory_MemLoc_ActLaws__B__B_389b3f67eaf6
