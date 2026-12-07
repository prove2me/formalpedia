-- Prove2me | Theorems.hex_9a.hex_4a.Thm_GlobalTheory_ArchJointCont_exists_adm
-- name    : GlobalTheory.ArchJointCont.exists_adm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:21:20.195993+00:00
-- url     : https://prove2.me/theorems/9a4a8495-40ba-5919-9eef-6edee276b9fc
-- title:
--   Arch Joint Cont: exists adm
-- statement:
--   The Arch Joint Cont construction uses the exists adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilLineGoodModelAction.lean#L55-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilLineGoodModelAction.lean#L55-L80

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_86.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLineGoodModelPolynomial
import Definitions.hex_84.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOfTensEq
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSmulSemi
import Definitions.hex_14.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLineGoodModelAction
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM Filter Topology
open scoped SchwartzMap GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
noncomputable section
open GlobalTheory GlobalTheory.ArchJointCont

theorem GlobalTheory.ArchJointCont.exists_adm (F : Type) [Field F] [NumberField F] {κ : Type} [Fintype κ] (T : SInf F κ →L[ℂ] ℂ) :
    ∃ l ∈ (adeleClass F).adm κ, ∀ (f : SInf F κ) (g : (κ → IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) → ℂ),
      l (pureA F ⇑f g) = g 0 * T f := by sorry
