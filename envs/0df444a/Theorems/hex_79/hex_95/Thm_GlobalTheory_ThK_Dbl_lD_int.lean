-- Prove2me | Theorems.hex_79.hex_95.Thm_GlobalTheory_ThK_Dbl_lD_int
-- name    : GlobalTheory.ThK.Dbl.lD_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:00:13.621484+00:00
-- url     : https://prove2.me/theorems/79959d9a-e945-52aa-8cb6-2c05692fa0e3
-- title:
--   Dbl: l D int
-- statement:
--   The Dbl construction uses the l D int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ThetaBox.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ThetaBox.lean#L33-L34

import Definitions.hex_d9.hex_7b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SliceSeminorm
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_3e.hex_96.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsEqAdelicCharMul
import Definitions.hex_6b.hex_54.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumStarAndSchAStar
import Definitions.hex_5c.hex_60.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThetaBox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GroundTheory.Automorphic.GJMatrix GroundTheory.Global
attribute [local instance 100000] measurableSpace_adeleRing
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}
  {Φ : (κ ⊕ κ → AF F) → ℂ}

theorem GlobalTheory.ThK.Dbl.lD_int (h : Φ ∈ schA F (κ ⊕ κ)) : lD F κ Φ = ∫ u, Φ (Sum.elim u u) ∂adeleMeasurePi F := by sorry
