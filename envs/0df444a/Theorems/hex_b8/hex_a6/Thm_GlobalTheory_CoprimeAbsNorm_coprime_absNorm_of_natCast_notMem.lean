-- Prove2me | Theorems.hex_b8.hex_a6.Thm_GlobalTheory_CoprimeAbsNorm_coprime_absNorm_of_natCast_notMem
-- name    : GlobalTheory.CoprimeAbsNorm.coprime_absNorm_of_natCast_notMem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:42:35.349221+00:00
-- url     : https://prove2.me/theorems/b8a6af9d-99f1-4556-b1f2-c30a7a21f79b
-- title:
--   Coprime Abs Norm: coprime abs Norm of nat Cast not Mem
-- statement:
--   The Coprime Abs Norm construction uses the coprime abs Norm of nat Cast not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoprimeAbsNormOfNatCastNotMem.lean#L7-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoprimeAbsNormOfNatCastNotMem.lean#L7-L35

import Mathlib
import Definitions.hex_b6.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoprimeAbsNormOfNatCastNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CoprimeAbsNorm
open NumberField IsDedekindDomain

theorem GlobalTheory.CoprimeAbsNorm.coprime_absNorm_of_natCast_notMem {E : Type} [Field E] [NumberField E]
    {P : HeightOneSpectrum (RingOfIntegers E)} {m : ℕ}
    (hm : (m : RingOfIntegers E) ∉ P.asIdeal) :
    Nat.Coprime m (Ideal.absNorm P.asIdeal) := by sorry
