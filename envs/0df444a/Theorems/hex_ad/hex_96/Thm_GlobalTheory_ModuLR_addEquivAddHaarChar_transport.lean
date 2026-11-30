-- Prove2me | Theorems.hex_ad.hex_96.Thm_GlobalTheory_ModuLR_addEquivAddHaarChar_transport
-- name    : GlobalTheory.ModuLR.addEquivAddHaarChar_transport
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:38:08.276126+00:00
-- url     : https://prove2.me/theorems/ad960d98-f356-5f99-a70c-aa1f059a9482
-- title:
--   Modu LR: add Equiv Add Haar Char transport
-- statement:
--   The Modu LR construction uses the add Equiv Add Haar Char transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRestrictScalarsMatrixLeftRightMulAdeleTens.lean#L15-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRestrictScalarsMatrixLeftRightMulAdeleTens.lean#L15-L45

import Mathlib
import Definitions.hex_23.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecCEApply
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_fb.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRestrictScalarsMatrixLeftRightMulAdeleTens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Matrix NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.ModuLR
open scoped NNReal ENNReal TensorProduct
noncomputable section
open scoped Kronecker
open GlobalTheory GlobalTheory.ModuLR

theorem GlobalTheory.ModuLR.addEquivAddHaarChar_transport {A B : Type} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [LocallyCompactSpace A] [MeasurableSpace A] [BorelSpace A] [AddCommGroup B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] [LocallyCompactSpace B] [MeasurableSpace B] [BorelSpace B]
    (e : A ≃ₜ+ B) (φ : A ≃ₜ+ A) :
    addEquivAddHaarChar ((e.symm.trans φ).trans e) = addEquivAddHaarChar φ := by sorry
