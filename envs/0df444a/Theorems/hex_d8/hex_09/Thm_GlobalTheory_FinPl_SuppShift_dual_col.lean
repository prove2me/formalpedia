-- Prove2me | Theorems.hex_d8.hex_09.Thm_GlobalTheory_FinPl_SuppShift_dual_col
-- name    : GlobalTheory.FinPl.SuppShift.dual_col
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:39:25.673955+00:00
-- url     : https://prove2.me/theorems/d8091d40-11fb-5339-9f8a-94810213aff0
-- title:
--   Supp Shift: dual col
-- statement:
--   The Supp Shift construction uses the dual col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/JacobiToBesselFlatMapSupportProof.lean#L223-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/JacobiToBesselFlatMapSupportProof.lean#L223-L300

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselToJacobiFlatMapVacuumAtGoodPlace
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_70.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeIndicatorOnSplitHalfEqHalfIndicator
import Definitions.hex_37.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeCompletionSelfAnnihilatorAtPlaces
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyIncAMulMemIntAt
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_a2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionSelfDualWittSplitAtPlaceStatement
import Definitions.hex_d3.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeStabilizersFixWeilVacuumOnPlaceSeStatement
import Definitions.hex_e6.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JacobiToBesselFlatMapSupportProof
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_e1.hex_d0.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_adj
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_3f.hex_ff.Thm_Formalism_FourierDecayAlt_P_LEx1_adj
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d2.hex_ef.Thm_Formalism_FourierDecayAlt_P_LEx2_adj
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin ExtUnramAt CharUnramAt)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.SuppShift
variable {D : D7}
set_option maxHeartbeats 1600000

theorem GlobalTheory.FinPl.SuppShift.dual_col {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {V V₀ W : HSp D} {ρ : ℕ} (dV : HypDec V V₀ ρ)
    {LV : Lat V} {LV₀ : Lat V₀} {LW : Lat W} (hV : IsSelfDualC V LV) (hW : IsSelfDualC W LW) {v : Pl D}
    (hm : MonoAt dV LV LV₀ v) (x : Mx D W.rank ρ) {β : Type} (𝔉 : (WO V W → ℂ) → β → ℂ) (G : WO V W → ℂ) (hne : 𝔉 G ≠ 0)
    (hdual : ∀ a : Mx D W.rank ρ, MxAt (· = v) a → UInv W x a →
      𝔉 (heisO ψ V W (dV.extY W a) G) = ψ (symplO V W (dV.extX W x) (dV.extY W a)) • 𝔉 G)
    (g : GA D W) {a b : AE D} (hab : a + b = 1) (hfix : ∀ u ∈ latO V W (LV : Set _) (LW : Set _) (· = v),
      heisO ψ V W (a • (mt W g ⬝ u)) G = G ∧ heisO ψ V W (b • (mt W g ⬝ u)) G = G)
    (p p' : Mx D W.rank W.rank) (hp : adj p' ⬝ gA W = gA W ⬝ p) (hp' : ∀ y ∈ latV W LW (· = v), p' *ᵥ y ∈ latV W LW (· = v))
    (i : Fin ρ) (hi : ∀ j < i, ∀ k, (p ⬝ (mt W g⁻¹ ⬝ x)) k j = 0) (c : AE D) (hc : colMul dV.jX i c ∈ latV V LV (· = v)) :
    colMul (p ⬝ (mt W g⁻¹ ⬝ x)) i c ∈ latA W LW (· = v) := by sorry
