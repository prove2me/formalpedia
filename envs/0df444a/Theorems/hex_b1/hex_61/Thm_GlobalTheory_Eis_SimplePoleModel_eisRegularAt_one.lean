-- Prove2me | Theorems.hex_b1.hex_61.Thm_GlobalTheory_Eis_SimplePoleModel_eisRegularAt_one
-- name    : GlobalTheory.Eis.SimplePoleModel.eisRegularAt_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:40:58.74447+00:00
-- url     : https://prove2.me/theorems/b161c864-29df-5a11-b00c-11ebcf4c47ae
-- title:
--   Simple Pole Model: eis Regular At one
-- statement:
--   The Simple Pole Model construction uses the eis Regular At one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SiegelWeil₂/EisPoleLEZeroOfLt.lean#L58-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SiegelWeil₂/EisPoleLEZeroOfLt.lean#L58-L65

import Mathlib
import Definitions.hex_18.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinSimplePoleOfDoublingMethod_eea702fa33a2d0b6
import Definitions.hex_e2.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetGramSmul
import Definitions.hex_d7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDoubledGroupSelfDualLattice
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsFundamentalDomainOfHaar
import Definitions.hex_17.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisPoleLEZeroOfLt_84748e682f59ac30
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.SimplePoleModel
open GlobalTheory.Eis

theorem GlobalTheory.Eis.SimplePoleModel.eisRegularAt_one (hc : Published.SiegelEisensteinContinuation) (hp : Published.SiegelEisensteinSimplePole)
    {D : D7} {V : HSp D} (h0 : 0 < V.rank) {a : GL (Fin V.rank) (AE D)} (ha : IsMaj V a)
    {μ : (AE D)ˣ →* Circle} {b : ℕ} (hμ : IsHeckeChar D μ) (hb : ResEta D μ b)
    {s₁ : ℂ} {φ : GA D (dblSp V) → ℂ} (hφ : φ ∈ degPS V a μ s₁) (hab : V.rank < b) :
    EisRegularAt V (flat V a φ s₁) (((b : ℂ) - V.rank) / 2) 1 := by sorry
