-- Prove2me | Theorems.hex_50.hex_96.Thm_P2M_GlobalTheory_SmoothForms_NormInf_infMat_mul__d98322397751
-- name    : P2M_GlobalTheory_SmoothForms_NormInf_infMat_mul__d98322397751
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:41:33.390867+00:00
-- url     : https://prove2.me/theorems/5096b419-99ab-5911-9cf0-36f6128cd9f1
-- title:
--   P2 M Global Theory Smooth Forms Norm Inf inf Mat mul  d98322397751: P2 M Global Theory Smooth Forms Norm Inf inf Mat mul  d98322397751
-- statement:
--   The P2 M Global Theory Smooth Forms Norm Inf inf Mat mul  d98322397751 construction uses the P2 M Global Theory Smooth Forms Norm Inf inf Mat mul  d98322397751 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NormInfSubmultiplicativeLeAdelicHeight.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NormInfSubmultiplicativeLeAdelicHeight.lean#L49-L54

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_f7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormInfSubmultiplicativeLeAdelicHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory GlobalTheory.SmoothForms GlobalTheory.SmoothForms.NormInf

theorem P2M_GlobalTheory_SmoothForms_NormInf_infMat_mul__d98322397751 {D : D7} (θ : Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ) (V : HSp D) (g h : GA D V) :
    infMat D.sp.cm.sig V.gram θ (g * h) = infMat D.sp.cm.sig V.gram θ g * infMat D.sp.cm.sig V.gram θ h := by sorry

alias «GlobalTheory».«SmoothForms».«NormInf».«infMat_mul'» := P2M_GlobalTheory_SmoothForms_NormInf_infMat_mul__d98322397751
