-- Prove2me | Theorems.hex_d1.hex_f9.Thm_GlobalTheory_CompanionTheory_GunrLev_psiLev_holds
-- name    : GlobalTheory.CompanionTheory.GunrLev.psiLev_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:12:41.039487+00:00
-- url     : https://prove2.me/theorems/d1f9b061-3a88-5713-9af6-cb7db66489a3
-- title:
--   Gunr Lev: psi Lev holds
-- statement:
--   The Gunr Lev construction uses the psi Lev holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterLevelFormula.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterLevelFormula.lean#L14-L25

import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_2c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterLevelFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrLev
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gunr
open scoped TensorProduct

theorem GlobalTheory.CompanionTheory.GunrLev.psiLev_holds : PositivityTheory.SiegelWeilFormula.Gunr.PsiLev := by sorry
