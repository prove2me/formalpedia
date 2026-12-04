-- Prove2me | Theorems.hex_60.hex_dc.Thm_GlobalTheory_GalLift_rescale_mem
-- name    : GlobalTheory.GalLift.rescale_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:06:51.171159+00:00
-- url     : https://prove2.me/theorems/60dc699f-21b1-5145-b2a5-122f7f8ec364
-- title:
--   Gal Lift: rescale mem
-- statement:
--   The Gal Lift construction uses the rescale mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjFormsRescale.lean#L32-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjFormsRescale.lean#L32-L48

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_84.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjFormsRescale
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature
open scoped TensorProduct InnerProductSpace
open GlobalTheory.GalLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GalLift
variable {K S V W W' : Type} [Field K] [AddCommGroup S] [Module K S] [AddCommGroup V] [Module K V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup W'] [InnerProductSpace ℂ W']

theorem GlobalTheory.GalLift.rescale_mem {ι κ : Type} [Finite κ] (K0 : Subfield K) (bS : Module.Basis ι K S) (b : Module.Basis κ K V)
    (e e' : S ≃ₗ[K] V) (h : ∀ i j, b.repr (e (bS i)) j ∈ K0) (h' : ∀ i j, b.repr (e' (bS i)) j ∈ K0) (a : κ) :
    e' (e.symm (b a)) ∈ Submodule.span K0 (Set.range b) := by sorry
