-- Prove2me | Theorems.hex_97.hex_8e.Thm_GlobalTheory_T_psi_preserves_isomorphism
-- name    : GlobalTheory.T.psi_preserves_isomorphism
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:25:24.501527+00:00
-- url     : https://prove2.me/theorems/978e1e3c-96c8-51eb-aad1-a042ce6b5e0d
-- title:
--   T: psi preserves isomorphism
-- statement:
--   The T construction uses the psi preserves isomorphism property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PsiPreservesIsomorphismStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PsiPreservesIsomorphismStatement.lean#L7-L8

import Mathlib
import Definitions.hex_87.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PsiPreservesIsomorphism
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_15.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PsiPreservesIsomorphismStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.psi_preserves_isomorphism : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (A B : MRep k n), MIso A B → GIso (psiN A) (psiN B) := by sorry
