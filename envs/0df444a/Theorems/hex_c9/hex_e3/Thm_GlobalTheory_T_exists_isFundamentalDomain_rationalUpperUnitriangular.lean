-- Prove2me | Theorems.hex_c9.hex_e3.Thm_GlobalTheory_T_exists_isFundamentalDomain_rationalUpperUnitriangular
-- name    : GlobalTheory.T.exists_isFundamentalDomain_rationalUpperUnitriangular
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:20:29.848165+00:00
-- url     : https://prove2.me/theorems/c9e373c8-b28c-563b-960c-793f3913ef6a
-- title:
--   T: exists is Fundamental Domain rational Upper Unitriangular
-- statement:
--   The T construction uses the exists is Fundamental Domain rational Upper Unitriangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsFundamentalDomainRationalUpperUnitrianguStatement.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsFundamentalDomainRationalUpperUnitrianguStatement.lean#L11-L13

import Mathlib
import Definitions.hex_bf.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsFundamentalDomainRationalUpperUnitriangu
import Definitions.hex_b7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurDir
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_27.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsFundamentalDomainRationalUpperUnitrianguStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.JSW GroundTheory.Global.IdeleGroup Formalism.L2.Host
open scoped ENNReal nonZeroDivisors
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_isFundamentalDomain_rationalUpperUnitriangular : ∀ (E : Type) [Field E] [NumberField E] (a : ℕ) (μ : Measure (GA E a)),
    ∃ 𝓕₀ : Set (GA E a), IsFundamentalDomain (GlobalTheory.CellDec.NE E a) 𝓕₀ μ := by sorry
