-- Prove2me | Theorems.hex_7f.hex_ec.Thm_GlobalTheory_AscFin_DualParts_dual_parts
-- name    : GlobalTheory.AscFin.DualParts.dual_parts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:56:59.464646+00:00
-- url     : https://prove2.me/theorems/7fecef75-eaa2-53aa-9641-82b195387fa0
-- title:
--   Dual Parts: dual parts
-- statement:
--   The Dual Parts construction uses the dual parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobiToBesselPiecesMutualAnnihilators.lean#L201-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobiToBesselPiecesMutualAnnihilators.lean#L201-L251

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_37.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeCompletionSelfAnnihilatorAtPlaces
import Definitions.hex_79.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapPreservesVacuumProof
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridLatticesCompactSelfDualSplittingStatement
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_fd.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiToBesselPiecesMutualAnnihilators
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_20.hex_0a.Thm_GlobalTheory_GlEmbed_hY

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.DualParts
open GlobalTheory.MixModel.HypDec
variable {D : D7}
variable {V V₀ W W₀ : HSp D} {ρ σ : ℕ} (dV : HypDec V V₀ ρ) (dW : HypDec W W₀ σ)

theorem GlobalTheory.AscFin.DualParts.dual_parts (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsStdChar D ψ (-1)) {LV : Lat V} {LW : Lat W}
    (hV : IsSelfDualC V LV) (hW : IsSelfDualC W LW)
    (hX : ∀ y ∈ latV W LW (fun _ => True), (dW.jX * dW.pX) *ᵥ y ∈ latV W LW (fun _ => True))
    (hY : ∀ y ∈ latV W LW (fun _ => True), (dW.jY * dW.pY) *ᵥ y ∈ latV W LW (fun _ => True))
    (h0 : ∀ y ∈ latV V LV (fun _ => True), (dV.j0 * dV.p0) *ᵥ y ∈ latV V LV (fun _ => True)) :
    (∀ ξ : Mx D σ V₀.rank, MxAt (fun _ => True) ξ →
      (dV.ext0 W (dW.incX V₀ ξ) ∈ latO V W (LV : Set _) (LW : Set _) (fun _ => True) ↔
        ∀ η : Mx D σ V₀.rank, dV.ext0 W (dW.incY V₀ η) ∈ latO V W (LV : Set _) (LW : Set _) (fun _ => True) →
          ψ (symplO V₀ W (dW.incX V₀ ξ) (dW.incY V₀ η)) = 1)) ∧
    (∀ η : Mx D σ V₀.rank, MxAt (fun _ => True) η →
      (dV.ext0 W (dW.incY V₀ η) ∈ latO V W (LV : Set _) (LW : Set _) (fun _ => True) ↔
        ∀ ξ : Mx D σ V₀.rank, dV.ext0 W (dW.incX V₀ ξ) ∈ latO V W (LV : Set _) (LW : Set _) (fun _ => True) →
          ψ (symplO V₀ W (dW.incX V₀ ξ) (dW.incY V₀ η)) = 1)) := by sorry
