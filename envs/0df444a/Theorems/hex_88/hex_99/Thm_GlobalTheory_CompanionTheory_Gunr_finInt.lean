-- Prove2me | Theorems.hex_88.hex_99.Thm_GlobalTheory_CompanionTheory_Gunr_finInt
-- name    : GlobalTheory.CompanionTheory.Gunr.finInt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T21:23:07.099009+00:00
-- url     : https://prove2.me/theorems/8899d41f-5213-5bb4-a662-71fb2c3eccaa
-- title:
--   Gunr: fin Int
-- statement:
--   The Gunr construction uses the fin Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedFiniteIntegral.lean#L7-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedFiniteIntegral.lean#L7-L25

import Definitions.hex_c6.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_BasisSet
import Definitions.hex_3e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedFiniteIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Gunr
open NumberField IsDedekindDomain Filter

theorem GlobalTheory.CompanionTheory.Gunr.finInt : PositivityTheory.SiegelWeilFormula.Gunr.FinInt := by sorry
