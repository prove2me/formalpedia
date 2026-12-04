-- Prove2me | Theorems.hex_4e.hex_7d.Thm_GlobalTheory_RawLift_Model_schur_hyp_scalar
-- name    : GlobalTheory.RawLift.Model.schur_hyp_scalar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:16:54.185932+00:00
-- url     : https://prove2.me/theorems/4e7d649e-4584-5e3f-a140-8f8fafa30785
-- title:
--   Model: schur hyp scalar
-- statement:
--   The Model construction uses the schur hyp scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatIndexEqOneOfMem.lean#L65-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatIndexEqOneOfMem.lean#L65-L70

import Mathlib
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_d1.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatIndexEqOneOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RawLift GlobalTheory.RawLift.Model
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.RawLift.Model.schur_hyp_scalar (ψ : AddChar (AF D.host.F) ℂ) (S T' : HSp D) (c : ℂ) (w : WO S T') (f : WO S T' → ℂ) :
    (c • (LinearMap.id : Module.End ℂ (WO S T' → ℂ))) (heisO ψ S T' w f) =
      heisO ψ S T' w ((c • (LinearMap.id : Module.End ℂ (WO S T' → ℂ))) f) := by sorry
