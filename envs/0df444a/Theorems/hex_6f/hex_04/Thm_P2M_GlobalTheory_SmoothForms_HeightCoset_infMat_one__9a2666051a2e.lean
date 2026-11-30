-- Prove2me | Theorems.hex_6f.hex_04.Thm_P2M_GlobalTheory_SmoothForms_HeightCoset_infMat_one__9a2666051a2e
-- name    : P2M_GlobalTheory_SmoothForms_HeightCoset_infMat_one__9a2666051a2e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:45:39.205163+00:00
-- url     : https://prove2.me/theorems/6f046520-d0a2-569a-aafa-1b9307f6760f
-- title:
--   P2 M Global Theory Smooth Forms Height Coset inf Mat one  9a2666051a2e: P2 M Global Theory Smooth Forms Height Coset inf Mat one  9a2666051a2e
-- statement:
--   The P2 M Global Theory Smooth Forms Height Coset inf Mat one  9a2666051a2e construction uses the P2 M Global Theory Smooth Forms Height Coset inf Mat one  9a2666051a2e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/UnitaryAdelicHeightCosetLeNormInfPow.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/UnitaryAdelicHeightCosetLeNormInfPow.lean#L40-L44

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryAdelicHeightCosetLeNormInfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory GlobalTheory.SmoothForms GlobalTheory.SmoothForms.HeightCoset
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies
variable {D : D7}

theorem P2M_GlobalTheory_SmoothForms_HeightCoset_infMat_one__9a2666051a2e (θ : Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ) (V : HSp D) :
    infMat D.sp.cm.sig V.gram θ (1 : GA D V) = 1 := by sorry

alias «GlobalTheory».«SmoothForms».«HeightCoset».«infMat_one'» := P2M_GlobalTheory_SmoothForms_HeightCoset_infMat_one__9a2666051a2e
