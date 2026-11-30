-- Prove2me | Theorems.hex_74.hex_0a.Thm_GlobalTheory_FlatLift_projective_of_nilpotent_of_reduced_quotient
-- name    : GlobalTheory.FlatLift.projective_of_nilpotent_of_reduced_quotient
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:53:54.316147+00:00
-- url     : https://prove2.me/theorems/740acfc8-1a20-4c63-b634-ff3d705fa339
-- title:
--   Flat Lift: projective of nilpotent of reduced quotient
-- statement:
--   The Flat Lift construction uses the projective of nilpotent of reduced quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveReductionOfFlatLift.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveReductionOfFlatLift.lean#L16-L30

import Mathlib
import Definitions.hex_46.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOfPrincipalMaximalIdealOfKerSmulLeStatement
import Definitions.hex_e5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationMaximalIdealEqSpanNilpotentArtinianStatement
import Definitions.hex_82.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizedModuleMemAnnSpanSmulTopStatement
import Definitions.hex_93.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerSmulLeIdealSmulOfFreeStatement
import Definitions.hex_1d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalUniformiserAbovePrimeStatement
import Definitions.hex_82.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedFieldTensorIntFiniteReducedStatement
import Definitions.hex_ef.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedQuotTensorOfReducedModPStatement
import Definitions.hex_f3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnnihilatorLiftOfMulEqPStatement
import Definitions.hex_41.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfSurjectiveTensorSemilinearStatement
import Definitions.hex_0a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveReductionOfFlatLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.FlatLift

theorem GlobalTheory.FlatLift.projective_of_nilpotent_of_reduced_quotient (D : Type) [CommRing D] [IsArtinianRing D] (x : D) (hx : IsNilpotent x)
    (hr : IsReduced (D ⧸ Ideal.span {x})) (N : Type 1) [AddCommGroup N] [Module D N]
    [Module.Finite D N]
    (h : ∀ n : N, x • n = 0 → n ∈ Ideal.span {a : D | x * a = 0} • (⊤ : Submodule D N)) :
    Module.Projective D N := by sorry
