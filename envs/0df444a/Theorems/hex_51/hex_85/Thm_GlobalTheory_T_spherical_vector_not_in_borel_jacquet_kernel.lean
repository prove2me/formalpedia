-- Prove2me | Theorems.hex_51.hex_85.Thm_GlobalTheory_T_spherical_vector_not_in_borel_jacquet_kernel
-- name    : GlobalTheory.T.spherical_vector_not_in_borel_jacquet_kernel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:50:19.616986+00:00
-- url     : https://prove2.me/theorems/518537c6-d5c0-566c-9d66-57cb307a189e
-- title:
--   T: spherical vector not in borel jacquet kernel
-- statement:
--   The T construction uses the spherical vector not in borel jacquet kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SphericalVectorNotInBorelJacquetKernelStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SphericalVectorNotInBorelJacquetKernelStatement.lean#L6-L7

import Mathlib
import Definitions.hex_3c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SphericalVectorNotInBorelJacquetKernel
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_f8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SphericalVectorNotInBorelJacquetKernelStatement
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

theorem GlobalTheory.T.spherical_vector_not_in_borel_jacquet_kernel : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V), IsSmooth π → ∀ v ∈ twKer π (unipB k (Fin n)) 1, (∀ g ∈ KO k (Fin n), π g v = v) → v = 0 := by sorry
