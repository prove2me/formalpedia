-- Prove2me | Theorems.hex_d7.hex_28.Thm_GlobalTheory_QPl_Inhab_exists_qstep
-- name    : GlobalTheory.QPl.Inhab.exists_qstep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:38:53.098829+00:00
-- url     : https://prove2.me/theorems/d7289dc4-973f-5a41-b3b4-d44f7ff95ec2
-- title:
--   Inhab: exists qstep
-- statement:
--   The Inhab construction uses the exists qstep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsDoubleDescentOfParity.lean#L253-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsDoubleDescentOfParity.lean#L253-L284

import Mathlib
import Definitions.hex_e3.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsOneComb
import Definitions.hex_7b.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsDoubleDescentRanksOneThreeFive
import Definitions.hex_ec.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsDoubleStep
import Definitions.hex_34.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHeisenbergCombinationSplitPlaceDatumStatement
import Definitions.hex_36.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExchangeToPositionOneUniformInLevelStatement
import Definitions.hex_3b.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalZetaIntegralOpenSubgroup
import Definitions.hex_c4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalSchrodingerModelUniqTransportExistsStatement
import Definitions.hex_d4.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClosedEmbeddingAffPtUncurry
import Definitions.hex_e7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstVertexParahoricLevelChainTwist
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_68.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsDoubleDescentOfParity
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_b2.hex_db.Thm_GlobalTheory_Core_Rk_MITower_ker
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod ValuativeRel
open GlobalTheory.Unf.Inhab GlobalTheory.QPl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.QPl GlobalTheory.QPl.Inhab
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {σ : ℕ}
set_option maxHeartbeats 1000000

theorem GlobalTheory.QPl.Inhab.exists_qstep (hψ : IsStdChar D ψ (-1)) (S : Dbl2 ψ σ) {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (ν : Measure k) (hν : IsUnitVol ν)
    (q : GlobalTheory.FinPl.SplitPt D k) (ψk : AddChar k Circle) (hk : (ofSplit q).IsChar ψ ψk) (hc : HasConductor ψk 1)
    (n₀ n₁ n₂ : Type) [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] (c : ℕ)
    (F : Dbl (ofSplit q) S.B S.J S.B' n₀ n₁ n₂ c) (μ₁ μ₂ : kˣ →* ℂˣ) (c₁ : (ofSplit q).IsComp S.χ₁⁻¹ μ₁)
    (c₂ : (ofSplit q).IsComp S.χ₂⁻¹ μ₂) (o₁ : IsOpen (μ₁.ker : Set kˣ)) (o₂ : IsOpen (μ₂.ker : Set kˣ))
    (L₀ : Level (GL (n₀ ⊕ Fin (c + 1 + 1 + 1)) k)) (L₁ : Level (GL (n₁ ⊕ Fin (c + 1 + 1)) k)) (L₂ : Level (GL (n₂ ⊕ Fin (c + 1)) k))
    (op₀ : IsOpen (L₀.J : Set (GL (n₀ ⊕ Fin (c + 1 + 1 + 1)) k))) (co₁ : GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsCO L₁.J) (co₂ : GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsCO L₂.J)
    (le₁ : L₁.J ≤ KO k _) (le₂ : L₂.J ≤ KO k _) (Φ₁ : SB (Matrix (n₁ ⊕ Fin (c + 1 + 1)) (n₀ ⊕ Fin (c + 1 + 1 + 1)) k))
    (Φ₂ : SB (Matrix (n₂ ⊕ Fin (c + 1)) (n₁ ⊕ Fin (c + 1 + 1)) k)) (ty₁ : HasTypes μ₁ L₀ L₁ Φ₁.1) (ty₂ : HasTypes μ₂ L₁ L₂ Φ₂.1)
    (α : GL (n₀ ⊕ Fin (c + 1 + 1 + 1)) k) (γ₀ : GL (n₁ ⊕ Fin (c + 1 + 1)) k) (β₀ : GL (n₂ ⊕ Fin (c + 1)) k) :
    ∃ gl₀ gl₁ gl₂ loc₀ loc₁ loc₂ D₁ D₂ dat₁ dat₂ A₁ A₂ cov₁ cov₂ d₁ d₂ ent₁ ent₂ e₀ e₂ one₀ one₂ m₁ m₂ haar₁ haar₂ vol₁ vol₂,
      γ₀ ∈ A₁ ∧ β₀ ∈ A₂ ∧ ∃ Q : QStep S, Q = QStep.mk k ν hν q ψk hk hc n₀ n₁ n₂ c F gl₀ gl₁ gl₂ loc₀ loc₁ loc₂ μ₁ μ₂ c₁ c₂ o₁ o₂
        L₀ L₁ L₂ co₁ co₂ le₁ le₂ Φ₁ Φ₂ ty₁ ty₂ D₁ D₂ dat₁ dat₂ α A₁ A₂ cov₁ cov₂ d₁ d₂ ent₁ ent₂ e₀ e₂ one₀ one₂
        m₁ m₂ haar₁ haar₂ vol₁ vol₂ := by sorry
