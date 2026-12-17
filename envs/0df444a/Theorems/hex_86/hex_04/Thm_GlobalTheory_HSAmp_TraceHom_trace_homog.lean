-- Prove2me | Theorems.hex_86.hex_04.Thm_GlobalTheory_HSAmp_TraceHom_trace_homog
-- name    : GlobalTheory.HSAmp.TraceHom.trace_homog
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:19:22.959481+00:00
-- url     : https://prove2.me/theorems/860467b6-5cdd-5a4f-9816-4958bba061e1
-- title:
--   Trace Hom: trace homog
-- statement:
--   The Trace Hom construction uses the trace homog property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomogeneousIntTraceSectionTuple.lean#L13-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomogeneousIntTraceSectionTuple.lean#L13-L59

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_b8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMonicOverMvPolynomialStatement
import Definitions.hex_c3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPolyringOfIntegralClosureRangeStatement
import Definitions.hex_74.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreeLeOfIntegralAtInfinityStatement
import Definitions.hex_fb.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHomogeneousDehomogenizeStatement
import Definitions.hex_dd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomogeneousIntTraceSectionTuple
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MvPolynomial GlobalTheory.HSAmp
set_option autoImplicit false
open GlobalTheory GlobalTheory.HSAmp GlobalTheory.HSAmp.TraceHom

theorem GlobalTheory.HSAmp.TraceHom.trace_homog : ∀ (K : Type) [Field K] [CharZero K] (D : ℕ) (x : Fin (D + 1) → K), (∀ j, x j ≠ 0) →
    AlgebraicIndependent ℤ (fun j : Fin D => x j.succ / x 0) → FiniteDimensional (ratF x) K →
    ∀ (q : ℕ) (w : K), (∀ l, IsIntegral (ratR x l) (w / x l ^ q)) →
    ∃ T : MvPolynomial (Fin (D + 1)) ℤ, T.IsHomogeneous q ∧
      (Algebra.trace (ratF x) K (w / x 0 ^ q) : K) = aeval (fun l => x l / x 0) T := by sorry
