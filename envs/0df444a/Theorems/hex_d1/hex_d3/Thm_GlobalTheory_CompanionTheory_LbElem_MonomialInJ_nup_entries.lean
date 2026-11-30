-- Prove2me | Theorems.hex_d1.hex_d3.Thm_GlobalTheory_CompanionTheory_LbElem_MonomialInJ_nup_entries
-- name    : GlobalTheory.CompanionTheory.LbElem.MonomialInJ.nup_entries
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:19:14.802175+00:00
-- url     : https://prove2.me/theorems/d1d3f143-1b43-5823-a31f-439bdda27cbb
-- title:
--   Monomial In J: nup entries
-- statement:
--   The Monomial In J construction uses the nup entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PermEqOneOfMonomialMem.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PermEqOneOfMonomialMem.lean#L29-L37

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_22.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialOfConjTorus
import Definitions.hex_31.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PermEqOneOfMonomialMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc GlobalTheory.CompanionTheory.LbElem.ConjMonomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LbElem GlobalTheory.CompanionTheory.LbElem.MonomialInJ
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.LbElem.MonomialInJ.nup_entries {N : ℕ} {c : GL (Fin N) k} (hc : c ∈ unipRad k (stdBlocks (ones N) (sum_ones N))) :
    (∀ i j : Fin N, j < i → (c : Matrix (Fin N) (Fin N) k) i j = 0) ∧
      ∀ i : Fin N, (c : Matrix (Fin N) (Fin N) k) i i = 1 := by sorry
