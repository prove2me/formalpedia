-- Prove2me | Theorems.hex_cf.hex_4e.Thm_GlobalTheory_LocGL_isGeneric_twist_iff
-- name    : GlobalTheory.LocGL.isGeneric_twist_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:46:05.832125+00:00
-- url     : https://prove2.me/theorems/cf4e0a1f-5245-52fb-9d8a-90213908b1c7
-- title:
--   Loc GL: is Generic twist iff
-- statement:
--   The Loc GL construction uses the is Generic twist iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NontrivialTwJacquetOfSurjective.lean#L316-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NontrivialTwJacquetOfSurjective.lean#L316-L319

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix MeasureTheory
open scoped Topology
open GlobalTheory GlobalTheory.LocGL
variable {k : Type} [Field k] {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {N : ℕ}
variable [TopologicalSpace k]

theorem GlobalTheory.LocGL.isGeneric_twist_iff {π : Representation ℂ (GL (Fin N) k) V} (χ : kˣ →* ℂˣ) :
    IsGeneric (twist π (detChar (Fin N) χ)) ↔ IsGeneric π := by sorry
