-- Prove2me | Theorems.hex_9d.hex_76.Thm_Formalism_DivisionValues_indexChange_mul
-- name    : Formalism.DivisionValues.indexChange_mul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T17:53:41.009162+00:00
-- url     : https://prove2.me/theorems/9d7604f5-6a81-46b4-8435-2ef7db0fc9a6
-- title:
--   Division Values: index Change mul
-- statement:
--   The Division Values construction uses the index Change mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/IdxChange.lean#L258-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/IdxChange.lean#L258-L265

import Mathlib
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_a8.hex_2b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_IdxChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module IsDedekindDomain Formalism.HermitianLatticesTheory
open scoped Matrix nonZeroDivisors
noncomputable section
open Formalism Formalism.DivisionValues
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {d : ℕ}

theorem Formalism.DivisionValues.indexChange_mul (v : HeightOneSpectrum R) {A B : Matrix (Fin d) (Fin d) K}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) (PA : IdxChangeP v A) (PB : IdxChangeP v B) :
    IdxChangeP v (A * B) := by sorry
