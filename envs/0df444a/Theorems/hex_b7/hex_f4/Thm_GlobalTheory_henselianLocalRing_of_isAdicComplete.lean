-- Prove2me | Theorems.hex_b7.hex_f4.Thm_GlobalTheory_henselianLocalRing_of_isAdicComplete
-- name    : GlobalTheory.henselianLocalRing_of_isAdicComplete
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:48:49.866553+00:00
-- url     : https://prove2.me/theorems/b7f41c44-ca4c-5210-ada8-6ff9b89f8ae0
-- title:
--   Global Theory: henselian Local Ring of is Adic Complete
-- statement:
--   The Global Theory construction uses the henselian Local Ring of is Adic Complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteAlgebrasOverHenselianAndComplete.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteAlgebrasOverHenselianAndComplete.lean#L40-L42

import Mathlib
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open IsLocalRing TensorProduct
universe u
open IsLocalRing TensorProduct

theorem GlobalTheory.henselianLocalRing_of_isAdicComplete (R : Type*) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] : HenselianLocalRing R := by sorry
