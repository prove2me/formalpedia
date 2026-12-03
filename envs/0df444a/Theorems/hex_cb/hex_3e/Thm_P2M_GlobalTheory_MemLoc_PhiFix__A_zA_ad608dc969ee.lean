-- Prove2me | Theorems.hex_cb.hex_3e.Thm_P2M_GlobalTheory_MemLoc_PhiFix__A_zA_ad608dc969ee
-- name    : P2M_GlobalTheory_MemLoc_PhiFix__A_zA_ad608dc969ee
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T06:47:28.813307+00:00
-- url     : https://prove2.me/theorems/cb3e34b2-cf5e-57b1-aa06-ac545baec351
-- title:
--   P2 M Global Theory Mem Loc Phi Fix  A z A ad608dc969ee: P2 M Global Theory Mem Loc Phi Fix  A z A ad608dc969ee
-- statement:
--   The P2 M Global Theory Mem Loc Phi Fix  A z A ad608dc969ee construction uses the P2 M Global Theory Mem Loc Phi Fix  A z A ad608dc969ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AcrisFrobeniusFixedEqPadicInt.lean#L212-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AcrisFrobeniusFixedEqPadicInt.lean#L212-L213

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_7b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsBdRPlusSectionOfTheta
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_97.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisFrobeniusFixedEqPadicInt
import Theorems.hex_08.hex_39.Thm_P2M_FrobeniusGeneratorA_Bridge__A_zA_8036cf360253

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.PhiFix
variable (l : ℕ) [Fact l.Prime]

theorem P2M_GlobalTheory_MemLoc_PhiFix__A_zA_ad608dc969ee (z : ℤ_[l]) : Per.φA l (Per.zA l z) = Per.zA l z := by sorry

alias «GlobalTheory».«MemLoc».«PhiFix».«φA_zA» := P2M_GlobalTheory_MemLoc_PhiFix__A_zA_ad608dc969ee
