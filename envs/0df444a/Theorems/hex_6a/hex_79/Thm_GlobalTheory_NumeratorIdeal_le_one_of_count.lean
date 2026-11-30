-- Prove2me | Theorems.hex_6a.hex_79.Thm_GlobalTheory_NumeratorIdeal_le_one_of_count
-- name    : GlobalTheory.NumeratorIdeal.le_one_of_count
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:03:54.506603+00:00
-- url     : https://prove2.me/theorems/6a797146-8c8a-5958-b1aa-5446d09a22a0
-- title:
--   Numerator Ideal: le one of count
-- statement:
--   The Numerator Ideal construction uses the le one of count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNumeratorIdealOfAntiInvariantDivisor.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNumeratorIdealOfAntiInvariantDivisor.lean#L36-L44

import Mathlib
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumeratorIdealOfAntiInvariantDivisor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Pj
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.NumeratorIdeal
variable {R : Type} [CommRing R] [IsDedekindDomain R] (K : Type) [Field K] [Algebra R K]
  [IsFractionRing R K]

theorem GlobalTheory.NumeratorIdeal.le_one_of_count {I : FractionalIdeal R⁰ K} (hI : I ≠ 0)
    (h : ∀ v : HeightOneSpectrum R, 0 ≤ FractionalIdeal.count K v I) : I ≤ 1 := by sorry
