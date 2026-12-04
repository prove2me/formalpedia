-- Prove2me | Theorems.hex_7c.hex_78.Thm_Formalism_L2_Col_heckeSet_conj_eq_topNeighbour
-- name    : Formalism.L2.Col.heckeSet_conj_eq_topNeighbour
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:05:57.385297+00:00
-- url     : https://prove2.me/theorems/7c788790-193e-55da-8960-1e0721ba5199
-- title:
--   Col: hecke Set conj eq top Neighbour
-- statement:
--   The Col construction uses the hecke Set conj eq top Neighbour property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/NeighbourConjOfTopNeighbour.lean#L207-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/NeighbourConjOfTopNeighbour.lean#L207-L221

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

theorem Formalism.L2.Col.heckeSet_conj_eq_topNeighbour {j : ℕ} (hj : j ≤ n) (g : DecoSet E n ST SG) :
    g.heckeSet (conjPrime₂ P).asIdeal j = (decoratedNeighbourAtPrime (conjPrime₂ P) g).heckeSet P.asIdeal (n - j) := by sorry
