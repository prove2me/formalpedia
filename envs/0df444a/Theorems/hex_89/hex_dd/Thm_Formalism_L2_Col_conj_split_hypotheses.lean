-- Prove2me | Theorems.hex_89.hex_dd.Thm_Formalism_L2_Col_conj_split_hypotheses
-- name    : Formalism.L2.Col.conj_split_hypotheses
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:15:25.026318+00:00
-- url     : https://prove2.me/theorems/89dd9d1f-1032-52d6-92b6-b8d5821ab7c7
-- title:
--   Col: conj split hypotheses
-- statement:
--   The Col construction uses the conj split hypotheses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/NeighbourConjOfTopNeighbour.lean#L200-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/NeighbourConjOfTopNeighbour.lean#L200-L205

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_fe.hex_91.Def_Formalism_LocalToGlobal_Columns_NeighbourConjOfTopNeighbour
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
variable (P : HeightOneSpectrum (𝓞 E)) (hne : conjPrime₂ P ≠ P) (hST : ∀ R : ST, R.1 ≠ P ∧ R.1 ≠ conjPrime₂ P)
  (hSG : ∀ w : SG, w.1 ≠ P ∧ w.1 ≠ conjPrime₂ P)
include hne hST hSG

theorem Formalism.L2.Col.conj_split_hypotheses : conjPrime₂ (conjPrime₂ P) ≠ conjPrime₂ P ∧ (∀ R : ST, R.1 ≠ conjPrime₂ P ∧ R.1 ≠ conjPrime₂ (conjPrime₂ P)) ∧
    (∀ w : SG, w.1 ≠ conjPrime₂ P ∧ w.1 ≠ conjPrime₂ (conjPrime₂ P)) := by sorry
