-- Prove2me | Theorems.hex_81.hex_7c.Thm_GlobalTheory_CompanionTheory_AdelicCharLocal_psiBasic
-- name    : GlobalTheory.CompanionTheory.AdelicCharLocal.psiBasic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T21:18:28.437477+00:00
-- url     : https://prove2.me/theorems/817cb001-606a-5309-945c-b66abd05b9e6
-- title:
--   Adelic Char Local: psi Basic
-- statement:
--   The Adelic Char Local construction uses the psi Basic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BasicCharacterLocalComponent.lean#L22-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BasicCharacterLocalComponent.lean#L22-L35

import Mathlib
import Definitions.hex_c6.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_BasisSet
import Definitions.hex_fe.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasicCharacterLocalComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicCharLocal
open NumberField IsDedekindDomain

theorem GlobalTheory.CompanionTheory.AdelicCharLocal.psiBasic : PositivityTheory.SiegelWeilFormula.Gunr.PsiBasic := by sorry
