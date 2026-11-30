-- Prove2me | Theorems.hex_59.hex_e0.Thm_GlobalTheory_NumeratorIdeal_mem_iff_valuation
-- name    : GlobalTheory.NumeratorIdeal.mem_iff_valuation
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:03:31.663614+00:00
-- url     : https://prove2.me/theorems/59e00eff-a8ee-5260-bfde-35929aacba83
-- title:
--   Numerator Ideal: mem iff valuation
-- statement:
--   The Numerator Ideal construction uses the mem iff valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNumeratorIdealOfAntiInvariantDivisor.lean#L55-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNumeratorIdealOfAntiInvariantDivisor.lean#L55-L65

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

theorem GlobalTheory.NumeratorIdeal.mem_iff_valuation {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) (x : K) :
    x ∈ I ↔ ∀ v : HeightOneSpectrum R,
      v.valuation K x ≤ WithZero.exp (-FractionalIdeal.count K v I) := by sorry
