-- Prove2me | Theorems.hex_49.hex_7f.Thm_P2M_GlobalTheory_SmoothForms_HeightCoset_infMat_mul__652bf5f82d5c
-- name    : P2M_GlobalTheory_SmoothForms_HeightCoset_infMat_mul__652bf5f82d5c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:45:41.177875+00:00
-- url     : https://prove2.me/theorems/497f755e-4c69-5265-a5a7-d04996345b25
-- title:
--   P2 M Global Theory Smooth Forms Height Coset inf Mat mul  652bf5f82d5c: P2 M Global Theory Smooth Forms Height Coset inf Mat mul  652bf5f82d5c
-- statement:
--   The P2 M Global Theory Smooth Forms Height Coset inf Mat mul  652bf5f82d5c construction uses the P2 M Global Theory Smooth Forms Height Coset inf Mat mul  652bf5f82d5c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/UnitaryAdelicHeightCosetLeNormInfPow.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/UnitaryAdelicHeightCosetLeNormInfPow.lean#L33-L38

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

theorem P2M_GlobalTheory_SmoothForms_HeightCoset_infMat_mul__652bf5f82d5c (θ : Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ) (V : HSp D) (g h : GA D V) :
    infMat D.sp.cm.sig V.gram θ (g * h) = infMat D.sp.cm.sig V.gram θ g * infMat D.sp.cm.sig V.gram θ h := by sorry

alias «GlobalTheory».«SmoothForms».«HeightCoset».«infMat_mul'» := P2M_GlobalTheory_SmoothForms_HeightCoset_infMat_mul__652bf5f82d5c
