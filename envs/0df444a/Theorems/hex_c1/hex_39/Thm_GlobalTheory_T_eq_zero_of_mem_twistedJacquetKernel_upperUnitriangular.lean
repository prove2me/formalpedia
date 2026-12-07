-- Prove2me | Theorems.hex_c1.hex_39.Thm_GlobalTheory_T_eq_zero_of_mem_twistedJacquetKernel_upperUnitriangular
-- name    : GlobalTheory.T.eq_zero_of_mem_twistedJacquetKernel_upperUnitriangular
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:05:16.787799+00:00
-- url     : https://prove2.me/theorems/c1391be5-63ae-5e43-a322-049645b6ccdf
-- title:
--   T: eq zero of mem twisted Jacquet Kernel upper Unitriangular
-- statement:
--   The T construction uses the eq zero of mem twisted Jacquet Kernel upper Unitriangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EqZeroOfMemTwistedJacquetKernelUpperUnitriangulaStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EqZeroOfMemTwistedJacquetKernelUpperUnitriangulaStatement.lean#L6-L7

import Mathlib
import Definitions.hex_8e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqZeroOfMemTwistedJacquetKernelUpperUnitriangula
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_6c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqZeroOfMemTwistedJacquetKernelUpperUnitriangulaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eq_zero_of_mem_twistedJacquetKernel_upperUnitriangular : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ψ : Fin n → kˣ →* ℂˣ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V), IsSmooth π → (∀ i, IsSmoothChar (ψ i)) → Ordered ψ → ∀ v ∈ twKer π (unipB k (Fin n)) 1, IsEig π (grp ψ) (theta ψ) v → v = 0 := by sorry
