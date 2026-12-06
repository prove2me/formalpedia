-- Prove2me | Theorems.hex_9d.hex_3f.Thm_GlobalTheory_Eis_SimplePoleModel_hypotheses_hold
-- name    : GlobalTheory.Eis.SimplePoleModel.hypotheses_hold
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:00:51.932881+00:00
-- url     : https://prove2.me/theorems/9d3f82ce-4727-5193-9d29-f9984a190d74
-- title:
--   Simple Pole Model: hypotheses hold
-- statement:
--   The Simple Pole Model construction uses the hypotheses hold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SiegelWeil₂/EisPoleLEZeroOfLt.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SiegelWeil₂/EisPoleLEZeroOfLt.lean#L23-L31

import Mathlib
import Definitions.hex_18.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinSimplePoleOfDoublingMethod_eea702fa33a2d0b6
import Definitions.hex_e2.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetGramSmul
import Definitions.hex_d7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDoubledGroupSelfDualLattice
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsFundamentalDomainOfHaar
import Definitions.hex_17.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisPoleLEZeroOfLt_84748e682f59ac30
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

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
open scoped Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes

theorem GlobalTheory.Eis.SimplePoleModel.hypotheses_hold (D : D7) (V : HSp D) (k : ℕ) (s₁ : ℂ) :
    ∃ (a : GL (Fin V.rank) (AE D)) (φ : GA D (dblSp V) → ℂ), IsMaj V a ∧
      HasIwasawa D.sp.cm.sig (dblSp V).gram (Khat V a) ∧ IsHeckeChar D 1 ∧ ResEta D 1 (2 * k) ∧
      φ ∈ degPS V a 1 s₁ ∧ ∀ g, φ g ≠ 0 := by sorry
