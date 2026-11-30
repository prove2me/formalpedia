-- Prove2me | Theorems.hex_be.hex_e5.Thm_GlobalTheory_GaugeEx_StepTr_frame_alg
-- name    : GlobalTheory.GaugeEx.StepTr.frame_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:08:30.595853+00:00
-- url     : https://prove2.me/theorems/bee5e5eb-d82b-50a4-92a8-325a00d9e25f
-- title:
--   Step Tr: frame alg
-- statement:
--   The Step Tr construction uses the frame alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryOneVectorStepCompatibleChangeOfBasis.lean#L122-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryOneVectorStepCompatibleChangeOfBasis.lean#L122-L135

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_08.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdHermitianFibreProductChangeOfBasisStatement
import Definitions.hex_af.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemenStatement
import Definitions.hex_f4.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryGroupPointsEquivOfChangeOfBasisStatement
import Definitions.hex_57.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOneVectorStepCompatibleChangeOfBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.StepTr

theorem GlobalTheory.GaugeEx.StepTr.frame_alg {S : Type} [CommRing S] {n m : ℕ} {g g₂ P : Matrix (Fin n) (Fin n) S}
    {k k₂ : Matrix (Fin m) (Fin m) S} {Q : GL (Fin m) S} {B B₂ : Matrix (Fin n) (Fin m) S}
    (hB : P * B₂ = B * Q.val) (h1 : g * P = P * g₂) (h2 : g₂ * B₂ = B₂ * k₂)
    (h3 : k * Q.val = Q.val * k₂) : g * B = B * k := by sorry
