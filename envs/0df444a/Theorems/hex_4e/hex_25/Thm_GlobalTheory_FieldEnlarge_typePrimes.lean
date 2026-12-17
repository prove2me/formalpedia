-- Prove2me | Theorems.hex_4e.hex_25.Thm_GlobalTheory_FieldEnlarge_typePrimes
-- name    : GlobalTheory.FieldEnlarge.typePrimes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:40:41.983988+00:00
-- url     : https://prove2.me/theorems/4e254ba5-dbcf-5012-9bfa-c0b1ea11eda2
-- title:
--   Field Enlarge: type Primes
-- statement:
--   The Field Enlarge construction uses the type Primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDatumFieldContainment.lean#L223-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDatumFieldContainment.lean#L223-L240

import Mathlib
import Definitions.hex_78.hex_53.Def_Formalism_LocalRingCardinality_SpanPowerMembership_CodeRecordDiscriminantLevel
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_71.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDatumFieldContainment
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldEnlarge
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂

theorem GlobalTheory.FieldEnlarge.typePrimes (D : D7) : THyp D.host := by sorry
