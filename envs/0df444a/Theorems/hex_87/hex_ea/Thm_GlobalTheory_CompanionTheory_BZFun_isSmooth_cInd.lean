-- Prove2me | Theorems.hex_87.hex_ea.Thm_GlobalTheory_CompanionTheory_BZFun_isSmooth_cInd
-- name    : GlobalTheory.CompanionTheory.BZFun.isSmooth_cInd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:43:35.215282+00:00
-- url     : https://prove2.me/theorems/87eafe98-e6ad-586c-8bde-29e80fe10133
-- title:
--   BZFun: is Smooth c Ind
-- statement:
--   The BZFun construction uses the is Smooth c Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsSmoothSmInd.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsSmoothSmInd.lean#L18-L24

import Mathlib
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_db.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothSmInd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZFun
variable {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.CompanionTheory.BZFun.isSmooth_cInd (H : Subgroup G) (σ : Representation ℂ H W) : IsSmooth (cInd H σ) := by sorry
