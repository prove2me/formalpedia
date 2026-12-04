-- Prove2me | Theorems.hex_9c.hex_72.Thm_GlobalTheory_Proof_PlaceExtensionValues_valuesIn_iff_forall_reps
-- name    : GlobalTheory.Proof.PlaceExtensionValues.valuesIn_iff_forall_reps
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:40:17.505561+00:00
-- url     : https://prove2.me/theorems/9c727181-d730-50a3-8fa4-ef35963b1585
-- title:
--   Place Extension Values: values In iff forall reps
-- statement:
--   The Place Extension Values construction uses the values In iff forall reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PlaceExtensionValues.lean#L148-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PlaceExtensionValues.lean#L148-L159

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_ee.hex_63.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_RationalFormValues
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlaceExtensionValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.RationalFormValues
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.PlaceExtensionValues
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.FWT
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m) (t : T)
  {K' : Type} [Field K'] {σ' : K' →+* ℂ}
variable (c' : VsV D i K' →ₛₗ[σ'] (R.cV i).W)

theorem GlobalTheory.Proof.PlaceExtensionValues.valuesIn_iff_forall_reps :
    ValuesIn R i t c' ↔ ∀ (Cl : Type) [Fintype Cl] (h : Cl → GA D (Vc D i)),
      Bridge.IsReps (Bridge.ratF (Vc D i)) (levJ R i t) (fun k => fin _ (h k)) → PlaceEx R i t h c' := by sorry
