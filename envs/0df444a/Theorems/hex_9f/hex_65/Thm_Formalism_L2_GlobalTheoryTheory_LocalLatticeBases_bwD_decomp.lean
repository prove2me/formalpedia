-- Prove2me | Theorems.hex_9f.hex_65.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_decomp
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_decomp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:11:15.767623+00:00
-- url     : https://prove2.me/theorems/9f658516-e1a7-4625-aedb-6c41c5b8e9b1
-- title:
--   Local Lattice Bases: bw D decomp
-- statement:
--   The Local Lattice Bases construction uses the bw D decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwDecomp.lean#L257-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwDecomp.lean#L257-L341

import Definitions.hex_71.hex_bd.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfDecompGlob
import Definitions.hex_44.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField
variable (O : Subring ℂ)
variable {O} {r : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_decomp (hL : bwD_Loc O) (N M : Matrix (Fin r) (Fin r) ℂ) (t : ℂ)
    (hM : bwD_Int O M) (hNM : N * M = 1) (htN : ∀ a b, t * N a b ∈ O)
    (j : Fin r) (av : Fin r → ℂ) (hav : ∀ k, av k ∈ O)
    (hcol : ∀ k, k ≠ j → ∀ a, N a k - N a j * av k ∈ O) :
    ∃ K₁ K₂ : Matrix (Fin r) (Fin r) ℂ, K₁ ∈ bwA_EO O r ∧ K₂ ∈ bwA_EO O r ∧ M.det ∈ O ∧ M.det ≠ 0 ∧
      N.det * M.det = 1 ∧ t * N.det ∈ O ∧
      N = K₁ * Matrix.diagonal (Function.update 1 j (M.det)⁻¹) * K₂ := by sorry
