-- Prove2me | Theorems.hex_c6.hex_bc.Thm_P2M_GlobalTheory_MemLoc_SecEx___zA_04272d1b3f14
-- name    : P2M_GlobalTheory_MemLoc_SecEx___zA_04272d1b3f14
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T06:33:13.475981+00:00
-- url     : https://prove2.me/theorems/c6bcc4c3-4a87-5188-aa4a-0fe819d40b1c
-- title:
--   P2 M Global Theory Mem Loc Sec Ex   z A 04272d1b3f14: P2 M Global Theory Mem Loc Sec Ex   z A 04272d1b3f14
-- statement:
--   The P2 M Global Theory Mem Loc Sec Ex   z A 04272d1b3f14 construction uses the P2 M Global Theory Mem Loc Sec Ex   z A 04272d1b3f14 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsBdRPlusSectionOfTheta.lean#L83-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsBdRPlusSectionOfTheta.lean#L83-L106

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_7b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsBdRPlusSectionOfTheta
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
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.SecEx
variable (l : ℕ) [Fact l.Prime]

theorem P2M_GlobalTheory_MemLoc_SecEx___zA_04272d1b3f14 (z : ℤ_[l]) :
    (Per.θ l (Per.zA l z) : ℂ_[l]) = ((algebraMap ℚ_[l] (Om l) (z : ℚ_[l]) : Om l) : ℂ_[l]) := by sorry

alias «GlobalTheory».«MemLoc».«SecEx».«θ_zA» := P2M_GlobalTheory_MemLoc_SecEx___zA_04272d1b3f14
