-- Prove2me | Theorems.hex_db.hex_0f.Thm_GlobalTheory_T_exists_bump_section_on_compact_unipotent
-- name    : GlobalTheory.T.exists_bump_section_on_compact_unipotent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:20:50.350659+00:00
-- url     : https://prove2.me/theorems/db0fb131-5574-5fe6-a029-314cab04e86a
-- title:
--   T: exists bump section on compact unipotent
-- statement:
--   The T construction uses the exists bump section on compact unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothVectorCompactUnipotentFixerStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothVectorCompactUnipotentFixerStatement.lean#L11-L12

import Mathlib
import Definitions.hex_de.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVectorCompactUnipotentFixer
import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_65.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenFns
import Definitions.hex_2a.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentRadicalDecompositionNormalStatement
import Definitions.hex_9c.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellUnipotentUniquenessClosedStatement
import Definitions.hex_5c.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVectorCompactUnipotentFixerStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.Rodier
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_bump_section_on_compact_unipotent : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle), Continuous ψ → ∀ (h N : ℕ) (d : Fin h → ℕ) (hd : ∑ a, d a = N) {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (Levi k fun a => Fin (d a)) W), IsSmooth ρ → ∀ v : W, ∃ L₀ : Subgroup (GL (Fin N) k), L₀ ≤ unipU k d hd ∧ IsCompact (L₀ : Set (GL (Fin N) k)) ∧ (∃ O : Set (GL (Fin N) k), IsOpen O ∧ O ∩ (unipU k d hd : Set (GL (Fin N) k)) = L₀) ∧ (∀ (l : GL (Fin N) k) (hl : l ∈ unipB k (Fin N)), l ∈ L₀ → whitChar ψ N ⟨l, hl⟩ = 1) ∧ ∃ f ∈ openFns d hd ρ, (∀ u ∈ L₀, f.1.1 (pm k (wOpen d hd) * u) = v) ∧ ∀ u ∈ unipU k d hd, u ∉ L₀ → f.1.1 (pm k (wOpen d hd) * u) = 0 := by sorry
