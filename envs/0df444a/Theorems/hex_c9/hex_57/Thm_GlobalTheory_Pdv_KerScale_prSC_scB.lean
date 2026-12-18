-- Prove2me | Theorems.hex_c9.hex_57.Thm_GlobalTheory_Pdv_KerScale_prSC_scB
-- name    : GlobalTheory.Pdv.KerScale.prSC_scB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T00:36:35.516604+00:00
-- url     : https://prove2.me/theorems/c9571442-eec8-590f-ab3b-3d1d96310624
-- title:
--   Ker Scale: pr SC sc B
-- statement:
--   The Ker Scale construction uses the pr SC sc B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TrueColumnChoicesKernelDatumAdaptedBases.lean#L93-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TrueColumnChoicesKernelDatumAdaptedBases.lean#L93-L104

import Mathlib
import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsEntC
import Definitions.hex_22.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ColNorm
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormNatCastEqOne
import Definitions.hex_51.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelEntryHypOfTrueColumnChoicesStatement
import Definitions.hex_e0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominantWeightPolynomialFunctionalMinorsStatement
import Definitions.hex_d9.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdaptedThKerEntC
import Definitions.hex_eb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnChoicesKernelDatumAdaptedBases
import Theorems.hex_ba.hex_f1.Thm_Formalism_BasicNotions_DGamMink_chTw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Pdv GlobalTheory.Pdv.KerScale
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.G Formalism.L2.Ker Classical
variable {D : D7} (P : Examples₂.EntPl D) (O : ∀ u μ, GL3Theta.LiftObj D (D.chTw u μ)) (B : PlaceMatrixFamily D)
  (a : ∀ w : D.what₂.places.Pl, D.what₂.Word → D.what₂.Tup → D.what₂.Tau → Cw D w)

theorem GlobalTheory.Pdv.KerScale.prSC_scB (hC : CanOnto P) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl) (i : ℕ) (hi : i < D.R.m)
    (c : (D.chTw u μ).cls i) (v : ValQ O u μ i) (φ : MvPolynomial ((Bool × HH D) × ℕ × Fin (D.R.N i)) (Cw D w)) :
    prSC P O (scB a B) u μ w i c v φ = ((∏ τ, ((a w u μ τ ^ i) ^ D.R.N i) ^ (-(D.chTw u μ).sSharp i τ)) *
      ∏ z, (a w u μ (tauPl D z) ^ i) ^ (nuD D u i z).card) * prSC P O B u μ w i c v φ := by sorry
