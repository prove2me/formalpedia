-- Prove2me | Theorems.hex_d0.hex_e8.Thm_P2M_GlobalTheory_MemLoc_SecEx_fontaineTheta_algebraMap__55fa5165a750
-- name    : P2M_GlobalTheory_MemLoc_SecEx_fontaineTheta_algebraMap__55fa5165a750
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T06:33:13.282332+00:00
-- url     : https://prove2.me/theorems/d0e88242-59c2-5734-9b83-baf9bed69b15
-- title:
--   P2 M Global Theory Mem Loc Sec Ex fontaine Theta algebra Map  55fa5165a750: P2 M Global Theory Mem Loc Sec Ex fontaine Theta algebra Map  55fa5165a750
-- statement:
--   The P2 M Global Theory Mem Loc Sec Ex fontaine Theta algebra Map  55fa5165a750 construction uses the P2 M Global Theory Mem Loc Sec Ex fontaine Theta algebra Map  55fa5165a750 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsBdRPlusSectionOfTheta.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsBdRPlusSectionOfTheta.lean#L53-L54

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

theorem P2M_GlobalTheory_MemLoc_SecEx_fontaineTheta_algebraMap__55fa5165a750 (a : Per.Ainf l) : Per.θP l (algebraMap _ _ a) = (Per.θ l a : ℂ_[l]) := by sorry

alias «GlobalTheory».«MemLoc».«SecEx».«fontaineTheta_algebraMap₂» := P2M_GlobalTheory_MemLoc_SecEx_fontaineTheta_algebraMap__55fa5165a750
