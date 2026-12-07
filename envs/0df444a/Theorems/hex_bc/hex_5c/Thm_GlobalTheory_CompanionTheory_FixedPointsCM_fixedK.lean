-- Prove2me | Theorems.hex_bc.hex_5c.Thm_GlobalTheory_CompanionTheory_FixedPointsCM_fixedK
-- name    : GlobalTheory.CompanionTheory.FixedPointsCM.fixedK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:25:40.139214+00:00
-- url     : https://prove2.me/theorems/bc5cca3c-47ee-52f9-9ba4-507e44a55c56
-- title:
--   Fixed Points CM: fixed K
-- statement:
--   The Fixed Points CM construction uses the fixed K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FixedFieldStructure.lean#L98-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FixedFieldStructure.lean#L98-L113

import Definitions.hex_45.hex_f4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_AlmostGoodOf
import Definitions.hex_3b.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FixedFieldStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FixedPointsCM
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.SiegelWeilU
open scoped TensorProduct

theorem GlobalTheory.CompanionTheory.FixedPointsCM.fixedK : PositivityTheory.SiegelWeilFormula.Gunr.FixedK := by sorry
