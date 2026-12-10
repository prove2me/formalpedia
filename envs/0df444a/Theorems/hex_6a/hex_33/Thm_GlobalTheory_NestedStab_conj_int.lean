-- Prove2me | Theorems.hex_6a.hex_33.Thm_GlobalTheory_NestedStab_conj_int
-- name    : GlobalTheory.NestedStab.conj_int
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T11:50:27.586489+00:00
-- url     : https://prove2.me/theorems/6a334f16-5c00-55ae-a957-71b8a264b2a8
-- title:
--   Nested Stab: conj int
-- statement:
--   The Nested Stab construction uses the conj int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceReductionsConjOfNestedFrameStabilisers.lean#L192-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceReductionsConjOfNestedFrameStabilisers.lean#L192-L219

import Mathlib
import Definitions.hex_96.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPatOne
import Definitions.hex_99.hex_06.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BesselCompatibility
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_a2.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRatDatum
import Definitions.hex_ac.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RestrictedBlockUnipotentSymmetric
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_43.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFiniteAdeleProjectionIntegralReductionStatement
import Definitions.hex_79.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemLevelIffSymmetricPositionEntryPattern
import Definitions.hex_2a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupElementsJacobiBessel
import Definitions.hex_92.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdempotentSubMulComplementEqComplement
import Definitions.hex_d9.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceUnitaryIntegralMatrixKeepsLattice
import Definitions.hex_e0.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSupportedAtSplitPlaceUnitaryMatrixEq
import Definitions.hex_d8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitIdempotentPrimeProjectionCorrespondence
import Definitions.hex_7a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DegreeOnePrimeReductionSplitPlaceDictionary
import Definitions.hex_8d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceReductionsConjOfNestedFrameStabilisers
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.NestedStab
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (FinPl SplitProj IsProjAt IsIdemOf rdA grpCo frCo)
variable {D : D7}
set_option maxHeartbeats 1000000

theorem GlobalTheory.NestedStab.conj_int {V : HSp D} {β₁ β₂ : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D)} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)}
    {N : ℕ} (hB : Formalism.IndefR.Lev.IsBaseFrame V β₁ Λ N) {e : Formalism.L2.Theta.AE D} {PP : Formalism.L2.DIV.Pl D.host.E}
    (hSt : ∀ κ ∈ GfC V, Formalism.IndefR.Lev.finE V κ ∈ Formalism.L2.DIV.St β₁ → Formalism.IndefR.Lev.finE V κ ∈ Formalism.L2.DIV.St β₂)
    {v : FinPl D} {φ : SplitProj D v} (hφe : IsIdemOf φ e) (hφP : IsProjAt φ PP) (r : v.adicCompletionIntegers D.host.F →+* kP PP)
    (hN : ∀ (a : Formalism.IndefR.Lev.EAf D) (ha : a ∈ Formalism.L2.Herm.intAf D.host.F D.host.E),
      ∃ h : GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting.rdE φ a ∈ v.adicCompletionIntegers D.host.F, r ⟨GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting.rdE φ a, h⟩ = resS D.host.F PP ⟨a, ha⟩)
    (ρ : Formalism.L2.Herm.intAf D.host.F D.host.E →+* v.adicCompletionIntegers D.host.F)
    (hρ : ∀ s, (ρ s : Fv D.host.F v) = GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting.rdE φ s)
    (h : GL (Fin V.rank) (v.adicCompletionIntegers D.host.F)) (p q : Fin V.rank) :
    (((frCo φ β₂)⁻¹ * frCo φ β₁ * Matrix.GeneralLinearGroup.map (algebraMap (v.adicCompletionIntegers D.host.F) (Fv D.host.F v)) h *
        ((frCo φ β₂)⁻¹ * frCo φ β₁)⁻¹ : GL (Fin V.rank) (Fv D.host.F v)) : Matrix (Fin V.rank) (Fin V.rank) (Fv D.host.F v)) p q ∈
        v.adicCompletionIntegers D.host.F := by sorry
