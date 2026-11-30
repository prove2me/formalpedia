-- Prove2me | Theorems.hex_be.hex_0c.Thm_GlobalTheory_LocGL_isGeneric_detRep_one
-- name    : GlobalTheory.LocGL.isGeneric_detRep_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:28:11.291455+00:00
-- url     : https://prove2.me/theorems/be0cd92e-c16c-5942-9130-1d19058d764d
-- title:
--   Loc GL: is Generic det Rep one
-- statement:
--   The Loc GL construction uses the is Generic det Rep one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NontrivialTwJacquetOfSurjective.lean#L342-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NontrivialTwJacquetOfSurjective.lean#L342-L344

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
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
variable [ValuativeRel k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.LocGL.isGeneric_detRep_one (χ : kˣ →* ℂˣ) : IsGeneric (detRep (Fin 1) χ) := by sorry
