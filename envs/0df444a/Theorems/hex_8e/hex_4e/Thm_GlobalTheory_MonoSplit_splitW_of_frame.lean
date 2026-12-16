-- Prove2me | Theorems.hex_8e.hex_4e.Thm_GlobalTheory_MonoSplit_splitW_of_frame
-- name    : GlobalTheory.MonoSplit.splitW_of_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:26:46.257891+00:00
-- url     : https://prove2.me/theorems/8e4ed70f-f83a-5b99-a64b-9c9d97e26abb
-- title:
--   Mono Split: split W of frame
-- statement:
--   The Mono Split construction uses the split W of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MonoAtOfSplitW.lean#L154-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MonoAtOfSplitW.lean#L154-L243

import Mathlib
import Definitions.hex_5b.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SymRead
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioOKOfRootOfUnity
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionCoreProjMulCoreEqOne
import Definitions.hex_30.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MonoAtOfSplitW
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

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

theorem GlobalTheory.MonoSplit.splitW_of_frame {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) {L : Lat S} {L₀ : Lat S₀} {n : Type} [Fintype n]
    [DecidableEq n] (F : GlobalTheory.LocMod.Frame k S.rank (n ⊕ Fin (2 * ρ + 1))) (F₀ : GlobalTheory.LocMod.Frame k S₀.rank (n ⊕ Unit))
    (lam mu : Fin ρ → k) (hlam : ∀ i, valuation k (lam i) = 1) (hmu : ∀ i, valuation k (mu i) = 1)
    (c1 : ∀ r a, F.β r (Sum.inl a) = (d.i₀.map (prE p) * F₀.β) r (Sum.inl a))
    (c2 : ∀ j : Fin (2 * ρ + 1), j.val = ρ → ∀ r, F.β r (Sum.inr j) = (d.i₀.map (prE p) * F₀.β) r (Sum.inr ()))
    (c3 : ∀ (i : Fin ρ) (j : Fin (2 * ρ + 1)), j.val = i.val → ∀ r, F.β r (Sum.inr j) = lam i * prE p (d.e r i))
    (c4 : ∀ (i : Fin ρ) (j : Fin (2 * ρ + 1)), j.val + i.val = 2 * ρ → ∀ r, F.β r (Sum.inr j) = mu i * prE p (d.e' r i))
    (hF : GlobalTheory.SeeSaw.IntIn p S F L) (hF₀ : GlobalTheory.SeeSaw.IntIn p S₀ F₀ L₀) : SplitW p d L L₀ := by sorry
