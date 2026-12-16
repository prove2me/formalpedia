-- Prove2me | Theorems.hex_b0.hex_a6.Thm_GlobalTheory_MonoSplit_rat_mem
-- name    : GlobalTheory.MonoSplit.rat_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:25:52.988851+00:00
-- url     : https://prove2.me/theorems/b0a6cf1e-f6b3-5100-af5b-a995e06869dd
-- title:
--   Mono Split: rat mem
-- statement:
--   The Mono Split construction uses the rat mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MonoAtOfSplitW.lean#L48-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MonoAtOfSplitW.lean#L48-L68

import Mathlib
import Definitions.hex_5b.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SymRead
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioOKOfRootOfUnity
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionCoreProjMulCoreEqOne
import Definitions.hex_30.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MonoAtOfSplitW
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_9a.hex_e8.Thm_Formalism_L2_G_Cmp_rat_mem
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_15.hex_41.Thm_GlobalTheory_Mem_Col2_IsSubLev_rat
import Theorems.hex_43.hex_b5.Thm_GlobalTheory_MixModel_rat_mem
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_39.hex_42.Thm_PI_TermsAtPtFiniteW_LeviW_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel ValuativeRel Matrix NumberField
open GlobalTheory.FinPl.FrameLat GlobalTheory.SeeSaw.SplitLat
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MonoSplit
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : SplitPt D k)

theorem GlobalTheory.MonoSplit.rat_mem {S S' : HSp D} {L : Lat S} {L' : Lat S'} (M : Matrix (Fin S'.rank) (Fin S.rank) D.host.E)
    (M' : Matrix (Fin S.rank) (Fin S'.rank) D.host.E) (hL : IsSelfDualC S L) (hL' : IsSelfDualC S' L')
    (hadj : S'.gram * M = M'ᴴ * S.gram)
    (h : ∀ u : Fin S.rank → k, atW p u ∈ latV S L (· = p.v) → atW p (M.map (prE p) *ᵥ u) ∈ latV S' L' (· = p.v))
    (h' : ∀ u : Fin S'.rank → k, atW p u ∈ latV S' L' (· = p.v) → atW p (M'.map (prE p) *ᵥ u) ∈ latV S L (· = p.v))
    {y : Fin S.rank → AE D} (hy : y ∈ latV S L (· = p.v)) : rat M *ᵥ y ∈ latV S' L' (· = p.v) := by sorry
