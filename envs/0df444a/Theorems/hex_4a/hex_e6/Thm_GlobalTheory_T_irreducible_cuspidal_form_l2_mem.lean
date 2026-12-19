-- Prove2me | Theorems.hex_4a.hex_e6.Thm_GlobalTheory_T_irreducible_cuspidal_form_l2_mem
-- name    : GlobalTheory.T.irreducible_cuspidal_form_l2_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:50:06.213806+00:00
-- url     : https://prove2.me/theorems/4ae62a33-2339-541a-9b27-77ff613d1a78
-- title:
--   T: irreducible cuspidal form l2 mem
-- statement:
--   The T construction uses the irreducible cuspidal form l2 mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IrreducibleCuspidalFormL2MemStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IrreducibleCuspidalFormL2MemStatement.lean#L7-L8

import Mathlib
import Definitions.hex_17.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleCuspidalFormL2Mem
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_89.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleCuspidalFormL2MemStatement
import Theorems.hex_d0.hex_d2.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsInvariant_topologicalClosure
import Theorems.hex_56.hex_09.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_topologicalClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.irreducible_cuspidal_form_l2_mem : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (μ : Measure (GA E a)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (H : Submodule ℂ (L2 (latticeGL E a) μ)), H ≤ L2cusp μ → IsIrredSubrep (R (latticeGL E a) μ) H → ∀ W : Submodule ℂ (Sm E a), IsStable W → (∀ φ ∈ W, IsAutForm φ ∧ ∃ h : MemL2Quotient (latticeGL E a) μ φ.1, h.toL2 ∈ H) → (classes W μ).topologicalClosure = H → ∀ φ : Sm E a, IsAutForm φ → ∀ h : MemL2Quotient (latticeGL E a) μ φ.1, h.toL2 ∈ H → φ ∈ W := by sorry
