-- Prove2me | Theorems.hex_b4.hex_24.Thm_GlobalTheory_GaugeTransport_gaugeVol_transport
-- name    : GlobalTheory.GaugeTransport.gaugeVol_transport
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:59:37.580147+00:00
-- url     : https://prove2.me/theorems/b424cc53-d0cd-5e69-af5c-72b4ad8303d8
-- title:
--   Gauge Transport: gauge Vol transport
-- statement:
--   The Gauge Transport construction uses the gauge Vol transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaugeVolumeEqOfSemilinearIsometryGenus.lean#L621-L696
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaugeVolumeEqOfSemilinearIsometryGenus.lean#L621-L696

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_11.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MuGPreimageConj
import Definitions.hex_4a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsClosedEmbeddingOfCongruenceSubgroupsConj
import Definitions.hex_79.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariant
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_f2.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeVolumeEqOfSemilinearIsometryGenus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open scoped TensorProduct NNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeTransport

theorem GlobalTheory.GaugeTransport.gaugeVol_transport : ∀ (I I' : AutInst) (e : I'.E ≃+* I.E) (A : Matrix (Fin I.n) (Fin I'.n) I.E) (xf : I.Gf), (∀ y, e (star y) = star (e y)) → I'.n = I.n → Aᴴ * I.J * A = I'.J.map e → (∀ y : Fin I'.n → I'.E, y ∈ I'.L ↔ A *ᵥ (fun i => e (y i)) ∈ lamX I (1, xf)) → ∀ (c : InfinitePlace I.F → ℝ) (μf : Measure I.Gf) [SigmaFinite μf] [μf.IsHaarMeasure] (c' : InfinitePlace I'.F → ℝ) (μf' : Measure I'.Gf) [SigmaFinite μf'] [μf'.IsHaarMeasure], IsGaugeAll I c → IsGaugeAll I' c' → gaugeVol I c μf = gaugeVol I' c' μf' := by sorry
