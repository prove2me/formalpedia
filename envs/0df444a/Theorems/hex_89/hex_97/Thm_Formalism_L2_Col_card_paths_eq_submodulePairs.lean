-- Prove2me | Theorems.hex_89.hex_97.Thm_Formalism_L2_Col_card_paths_eq_submodulePairs
-- name    : Formalism.L2.Col.card_paths_eq_submodulePairs
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:32:17.693151+00:00
-- url     : https://prove2.me/theorems/8997eacc-b0bf-574c-b53d-17f47d19ced3
-- title:
--   Col: card paths eq submodule Pairs
-- statement:
--   The Col construction uses the card paths eq submodule Pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardPathsEqSubmodulePairs.lean#L367-L527
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardPathsEqSubmodulePairs.lean#L367-L527

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_b7.hex_6e.Def_Formalism_LocalToGlobal_Columns_CardPathsEqSubmodulePairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.card_paths_eq_submodulePairs (P : HeightOneSpectrum (𝓞 E)) (hne : conjPrime₂ P ≠ P)
    (hST : ∀ R : ST, R.1 ≠ P ∧ R.1 ≠ conjPrime₂ P) (hSG : ∀ w : SG, w.1 ≠ P ∧ w.1 ≠ conjPrime₂ P)
    (d f : DecoSet E n ST SG) (hf : f.1.f = d.1.f) (hb : f.1.be = d.1.be)
    (hPM : ∀ p ∈ P.asIdeal, ∀ p' ∈ P.asIdeal, ∀ x ∈ f.1.N, p • p' • x ∈ d.1.N) (i j : ℕ) :
    Nat.card {e : DecoSet E n ST SG // e ∈ d.heckeSet P.asIdeal i ∧ f ∈ e.heckeSet P.asIdeal j} =
      Nat.card (submoduleChainSet (conjPrime₂ P) (d.1.N ⧸ (f.1.N ⊓ d.1.N).comap d.1.N.subtype) i j) := by sorry
