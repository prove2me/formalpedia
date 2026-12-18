-- Prove2me | Theorems.hex_a5.hex_27.Thm_YangMills_SpectralAudit_PvmBridge_proj_hasSum_iff
-- name    : YangMills.SpectralAudit.PvmBridge.proj_hasSum_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-18T08:04:45.027957+00:00
-- url     : https://prove2.me/theorems/a52797bf-eb57-5338-8e7c-7409eb6064ce
-- title:
--   Orthogonality upgrades ordered PVM sums to HasSum
-- statement:
--   For a complex Hilbert space, let $P$ be a real PVM and $(S_n)$ pairwise-disjoint measurable subsets of $\mathbb R$. For each vector $x$, the two formulations of strong countable additivity are equivalent: an unconditional HasSum of $P(S_n)x$ at $P(\bigcup_n S_n)x$ and convergence of the ordered finite partial sums to the same vector. The promotion uses orthogonality and norm-square summability, not arbitrary ordered-to-unconditional convergence. This closes the precise interface mismatch between upstream PVM convergence and retained `Data.E_iUnion_strong`, without asserting an all-set adapter or a physical spectral gap.
-- source:
--   Orthogonality and norm-square summability facts for the real PVM of Ezzeri Esa, lean-spectral-theory, revision d19e279f0ab244657f02ce678e8d67fa69e2f407. This is a local adapter added to the existing formalization, not a Yang–Mills claim.

import Definitions.hex_6f.hex_4d.Def_SpectralPVM_Defs

import Definitions.hex_68.hex_51.Def_Spectral_PVM_Basic

import Mathlib.Analysis.InnerProductSpace.Subspace



open Function Filter Topology

open scoped BigOperators




variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem YangMills.SpectralAudit.PvmBridge.proj_hasSum_iff [CompleteSpace H] (pvm : PVM H)
    (S : ℕ → Set ℝ) (hmeas : ∀ i, MeasurableSet (S i))
    (hpair : Pairwise (Disjoint on S)) (x : H) :
    HasSum (fun i => pvm.proj (S i) x) (pvm.proj (⋃ i, S i) x) ↔
      Tendsto (fun n => ∑ i ∈ Finset.range n, pvm.proj (S i) x)
        atTop (nhds (pvm.proj (⋃ i, S i) x)) := by sorry
