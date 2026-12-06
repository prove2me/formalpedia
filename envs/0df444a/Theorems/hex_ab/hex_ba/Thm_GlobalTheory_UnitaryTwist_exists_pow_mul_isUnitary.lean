-- Prove2me | Theorems.hex_ab.hex_ba.Thm_GlobalTheory_UnitaryTwist_exists_pow_mul_isUnitary
-- name    : GlobalTheory.UnitaryTwist.exists_pow_mul_isUnitary
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:12:12.237617+00:00
-- url     : https://prove2.me/theorems/abbacc73-1fbf-507b-be3f-788d36e0c28b
-- title:
--   Unitary Twist: exists pow mul is Unitary
-- statement:
--   The Unitary Twist construction uses the exists pow mul is Unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowMulIsUnitary.lean#L38-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowMulIsUnitary.lean#L38-L54

import Mathlib
import Definitions.hex_86.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ResidualSpectrumByClass_ddb5f91ade2d48c9
import Definitions.hex_bc.hex_83.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CuspidalMultiplicityOne_80fc95ebdfa5d9f7
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowMulIsUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.Published
noncomputable section
open GlobalTheory GlobalTheory.UnitaryTwist

theorem GlobalTheory.UnitaryTwist.exists_pow_mul_isUnitary : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (ω : HChar E) (a : ℕ),
    1 ≤ a → ∃ ν : HChar E, (ω * ν ^ a).IsUnitary := by sorry
