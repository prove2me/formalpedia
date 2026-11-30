-- Prove2me | Theorems.hex_a7.hex_ab.Thm_GroundTheory_Automorphic_ArchWhittakerC_KT_isClosed_divisorComponent
-- name    : GroundTheory.Automorphic.ArchWhittakerC.KT.isClosed_divisorComponent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:08:23.582031+00:00
-- url     : https://prove2.me/theorems/a7ab73d4-c33d-5472-909a-be51b371b995
-- title:
--   KT: is Closed divisor Component
-- statement:
--   The KT construction uses the is Closed divisor Component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/IsClosedDivisorComponent.lean#L300-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/IsClosedDivisorComponent.lean#L300-L301

import Mathlib
import Definitions.hex_17.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_IsSmCCre
import Definitions.hex_a0.hex_ac.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_IsClosedDivisorComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open GroundTheory.Automorphic.ArchWhittakerC.KT
open Matrix MeasureTheory Complex Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep GL2C H)

theorem GroundTheory.Automorphic.ArchWhittakerC.KT.isClosed_divisorComponent (n : ℕ) (q : ℤ) : IsClosed (W σ n q : Set H) := by sorry
