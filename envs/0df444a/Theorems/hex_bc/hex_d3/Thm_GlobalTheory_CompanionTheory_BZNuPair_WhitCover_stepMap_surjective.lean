-- Prove2me | Theorems.hex_bc.hex_d3.Thm_GlobalTheory_CompanionTheory_BZNuPair_WhitCover_stepMap_surjective
-- name    : GlobalTheory.CompanionTheory.BZNuPair.WhitCover.stepMap_surjective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:23:17.148782+00:00
-- url     : https://prove2.me/theorems/bcd39163-f281-4721-a182-64e8c7df153b
-- title:
--   Whit Cover: step Map surjective
-- statement:
--   The Whit Cover construction uses the step Map surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSubquotientEquiv.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSubquotientEquiv.lean#L27-L32

import Mathlib
import Definitions.hex_47.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhitImgMono
import Definitions.hex_ea.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTwoBlockIntertwinersSpanStatement
import Definitions.hex_f4.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSubquotientEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.CompanionTheory.BZNuPair
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZNuPair GlobalTheory.CompanionTheory.BZNuPair.WhitCover
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]

theorem GlobalTheory.CompanionTheory.BZNuPair.WhitCover.stepMap_surjective (ψ : AddChar k Circle) (d : Fin 2 → ℕ)
    (J : Representation ℂ (Levi k fun a => Fin (d a)) Y) (T T' : Subrepresentation J) :
    Function.Surjective (stepMap ψ d J T T') := by sorry
