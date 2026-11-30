-- Prove2me | Theorems.hex_b6.hex_d4.Thm_GroundTheory_Automorphic_ArchWhittakerC_KT_inner_compr
-- name    : GroundTheory.Automorphic.ArchWhittakerC.KT.inner_compr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:41:49.377947+00:00
-- url     : https://prove2.me/theorems/b6d4b4ff-967b-5e30-aa0c-f73d8131c6aa
-- title:
--   KT: inner compr
-- statement:
--   The KT construction uses the inner compr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/MultOneC.lean#L178-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/MultOneC.lean#L178-L180

import Mathlib
import Definitions.hex_a0.hex_ac.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_IsClosedDivisorComponent
import Definitions.hex_31.hex_20.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_MultOneC
import Theorems.hex_b8.hex_d5.Thm_GroundTheory_Automorphic_ArchWhittaker_eq_smul_one_of_commute
import Theorems.hex_10.hex_e4.Thm_GroundTheory_Automorphic_ArchWhittaker_eq_zero_of_forall_inner_map
import Theorems.hex_3d.hex_9f.Thm_GroundTheory_Automorphic_ArchWhittaker_inner_compr
import Theorems.hex_a7.hex_fa.Thm_GroundTheory_Automorphic_ArchWhittaker_topologicalClosure_span_orbit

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
open GroundTheory.Automorphic.ArchWhittaker (topologicalClosure_span_orbit eq_zero_of_forall_inner_map
  eq_smul_one_of_commute)
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep GL2C H)

theorem GroundTheory.Automorphic.ArchWhittakerC.KT.inner_compr (n : ℕ) (q : ℤ) (g : GL2C) (v w : W σ n q) :
    ⟪(w : H), (compr σ n q g v : H)⟫_ℂ = ⟪(w : H), σ g v⟫_ℂ := by sorry
