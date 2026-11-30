-- Prove2me | Theorems.hex_4d.hex_bb.Thm_GroundTheory_Automorphic_ArchWhittakerC_KT_inner_P_of_mem
-- name    : GroundTheory.Automorphic.ArchWhittakerC.KT.inner_P_of_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:08:25.986138+00:00
-- url     : https://prove2.me/theorems/4dbb0572-4661-583f-ac06-bdfbd2d99766
-- title:
--   KT: inner P of mem
-- statement:
--   The KT construction uses the inner P of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/IsClosedDivisorComponent.lean#L305-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/IsClosedDivisorComponent.lean#L305-L307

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

theorem GroundTheory.Automorphic.ArchWhittakerC.KT.inner_P_of_mem {n : ℕ} {q : ℤ} {y : H} (hy : y ∈ W σ n q) (u : H) :
    ⟪y, P σ n q u⟫_ℂ = ⟪y, u⟫_ℂ := by sorry
