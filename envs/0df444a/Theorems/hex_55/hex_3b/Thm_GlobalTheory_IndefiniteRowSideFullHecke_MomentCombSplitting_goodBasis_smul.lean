-- Prove2me | Theorems.hex_55.hex_3b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_MomentCombSplitting_goodBasis_smul
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting.goodBasis_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:07:11.240954+00:00
-- url     : https://prove2.me/theorems/553b2e7f-5bab-5243-8e92-8b95c7b2ef7b
-- title:
--   Moment Comb Splitting: good Basis smul
-- statement:
--   The Moment Comb Splitting construction uses the good Basis smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/MomentCombSplitting.lean#L125-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/MomentCombSplitting.lean#L125-L151

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_MomentCombSplitting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting

theorem GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting.goodBasis_smul (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) {p : ℕ} [Fact p.Prime] {N N' r N₀ : ℕ}
    (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E))
    (h₀ : Nat.Coprime N₀ p) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E)
    (hb : NNBasis D (tor0 D cc δ) δ p L L' b) :
    GoodBasis D cc δ L L' p N₀ (fun i => (N₀ : D.host.E) • b i) := by sorry
