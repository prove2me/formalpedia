-- Prove2me | Theorems.hex_4a.hex_3e.Thm_GlobalTheory_CompanionTheory_RmCharacter_wden_ne_zero
-- name    : GlobalTheory.CompanionTheory.RmCharacter.wden_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:53:20.900118+00:00
-- url     : https://prove2.me/theorems/4a3eaed0-ba74-57b5-aeb8-e62f3f7b99a4
-- title:
--   Rm Character: wden ne zero
-- statement:
--   The Rm Character construction uses the wden ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeylCharEqGtChar.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeylCharEqGtChar.lean#L24-L28

import Mathlib
import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_cd.hex_d0.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_AntitoneOfMemInterl
import Definitions.hex_c6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceDualWeylModuleInvRationalPointEqConjCharAt
import Definitions.hex_19.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylCharEqGtChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RmCharacter
open ReciprocityTheory.ChartRestriction.TR.Weyl PositivityTheory.RgBcC

theorem GlobalTheory.CompanionTheory.RmCharacter.wden_ne_zero {n : ℕ} {t : Fin n → ℂ} (ht : Function.Injective t) : wden n t ≠ 0 := by sorry
