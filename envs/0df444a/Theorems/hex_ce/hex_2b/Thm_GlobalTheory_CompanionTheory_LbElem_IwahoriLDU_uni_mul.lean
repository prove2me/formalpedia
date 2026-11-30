-- Prove2me | Theorems.hex_ce.hex_2b.Thm_GlobalTheory_CompanionTheory_LbElem_IwahoriLDU_uni_mul
-- name    : GlobalTheory.CompanionTheory.LbElem.IwahoriLDU.uni_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:38:08.773009+00:00
-- url     : https://prove2.me/theorems/ce2b4b22-acf6-584d-bfb3-227a87649f82
-- title:
--   Iwahori LDU: uni mul
-- statement:
--   The Iwahori LDU construction uses the uni mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowUnifLeOne.lean#L59-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowUnifLeOne.lean#L59-L88

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_22.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialOfConjTorus
import Definitions.hex_02.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowUnifLeOne
import Theorems.hex_cd.hex_81.Thm_GlobalTheory_CompanionTheory_LbElem_ConjMonomial_stdBlocks_ones

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
open GlobalTheory.CompanionTheory.LbElem.ConjMonomial (stdBlocks_ones)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LbElem GlobalTheory.CompanionTheory.LbElem.IwahoriLDU
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.LbElem.IwahoriLDU.uni_mul {N : ℕ} {R : Fin N → Fin N → Prop} (hR : ∀ i j l, R i j → R i l ∨ R l j)
    (hT : ∀ i l, i ≠ l → R i l ∨ R l i) {m : ℕ} {A B : Matrix (Fin N) (Fin N) k}
    (hA : Uni R m A) (hB : Uni R m B) : Uni R m (A * B) := by sorry
