-- Prove2me | Theorems.hex_77.hex_4f.Thm_GlobalTheory_RealApprox_units_of_free
-- name    : GlobalTheory.RealApprox.units_of_free
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:59:10.373237+00:00
-- url     : https://prove2.me/theorems/774f6db5-c071-5533-b06d-e2f165e38d97
-- title:
--   Real Approx: units of free
-- statement:
--   The Real Approx construction uses the units of free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemClosureUnitary.lean#L36-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemClosureUnitary.lean#L36-L78

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_f1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryTranspose
import Definitions.hex_dc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicSplit
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RealApprox
open scoped TensorProduct Matrix

theorem GlobalTheory.RealApprox.units_of_free {A R : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [CommRing R]
    [Algebra A R] [TopologicalSpace R] [IsModuleTopology A R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι A R) (h1 : IsOpen {x : A | IsUnit x})
    (h2 : ∀ x : A, IsUnit x → ContinuousAt Ring.inverse x) :
    IsOpen {x : R | IsUnit x} ∧ ∀ x : R, IsUnit x → ContinuousAt Ring.inverse x := by sorry
