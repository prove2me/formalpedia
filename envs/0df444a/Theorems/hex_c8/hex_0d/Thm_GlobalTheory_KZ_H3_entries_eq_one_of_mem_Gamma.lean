-- Prove2me | Theorems.hex_c8.hex_0d.Thm_GlobalTheory_KZ_H3_entries_eq_one_of_mem_Gamma
-- name    : GlobalTheory.KZ.H3.entries_eq_one_of_mem_Gamma
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:24:46.361846+00:00
-- url     : https://prove2.me/theorems/c80df61c-775f-4f26-82ef-0e495ed839e2
-- title:
--   H3: entries eq one of mem Gamma
-- statement:
--   The H3 construction uses the entries eq one of mem Gamma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHomogeneousPolyCocycleEqOnCongruence.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHomogeneousPolyCocycleEqOnCongruence.lean#L36-L40

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_8d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsScalarGamma1CapGamma0ModLevelStatement
import Definitions.hex_7f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCocycleExtensionOfNegCentralElementStatement
import Definitions.hex_8e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwoVarPolySubstMatrixBasicLawsStatement
import Definitions.hex_8d.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UniformCongruenceLevelGamma1CapGamma0Statement
import Definitions.hex_48.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHomogeneousPolyCocycleEqOnCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.H3

theorem GlobalTheory.KZ.H3.entries_eq_one_of_mem_Gamma {K : ℕ} {δ : SL(2, ℤ)} (hδ : δ ∈ CongruenceSubgroup.Gamma K)
    (i j : Fin 2) :
    (((δ : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod K) = (((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod K) := by sorry
