-- Prove2me | Theorems.hex_b8.hex_36.Thm_GlobalTheory_GaugeEx_StepTr_map_frame
-- name    : GlobalTheory.GaugeEx.StepTr.map_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:08:31.764495+00:00
-- url     : https://prove2.me/theorems/b83614cf-93ef-5340-9b3b-00e71b245075
-- title:
--   Step Tr: map frame
-- statement:
--   The Step Tr construction uses the map frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryOneVectorStepCompatibleChangeOfBasis.lean#L117-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryOneVectorStepCompatibleChangeOfBasis.lean#L117-L120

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

theorem GlobalTheory.GaugeEx.StepTr.map_frame {E S : Type} [CommRing E] [CommRing S] (φ : E →+* S) {n m : ℕ}
    {P : Matrix (Fin n) (Fin n) E} {Q : Matrix (Fin m) (Fin m) E} {B B₂ : Matrix (Fin n) (Fin m) E}
    (h : P * B₂ = B * Q) : P.map φ * B₂.map φ = B.map φ * Q.map φ := by sorry
