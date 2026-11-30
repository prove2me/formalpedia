-- Prove2me | Theorems.hex_72.hex_ae.Thm_ReciprocityTheory_ChartRestriction_L3_WA_BE_exists_gen
-- name    : ReciprocityTheory.ChartRestriction.L3.WA.BE.exists_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T10:47:06.111803+00:00
-- url     : https://prove2.me/theorems/72ae1337-b93a-5a29-9a4e-f3b71b2f472d
-- title:
--   BE: exists gen
-- statement:
--   The BE construction uses the exists gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/HermitianGenusExtension/SemilocalHermitianLattices/IsHermSemilocalLocRing.lean#L13-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/HermitianGenusExtension/SemilocalHermitianLattices/IsHermSemilocalLocRing.lean#L13-L42

import Definitions.hex_ef.hex_36.Def_Formalism_PeriodIntegrals_HermitianGenusExtension_SemilocalHermitianLattices_AlgebraMapNeZeroOfMemHcompl
import Definitions.hex_9d.hex_5d.Def_Formalism_PeriodIntegrals_HermitianGenusExtension_SemilocalHermitianLattices_IsHermSemilocalLocRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L3 ReciprocityTheory.ChartRestriction.L3.WA
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open ReciprocityTheory.ChartRestriction.L3.WA.BE

theorem ReciprocityTheory.ChartRestriction.L3.WA.BE.exists_gen {R : Type*} [CommRing R] [IsDedekindDomain R] {I P Q : Ideal R} (hI : I ≠ ⊥)
    (hP : P.IsPrime) (hQ : Q.IsPrime) :
    ∃ r ∈ I, r ≠ 0 ∧ ∃ s : R, s ∉ P ∧ s ∉ Q ∧ ∀ x ∈ I, ∃ y : R, s * x = r * y := by sorry
