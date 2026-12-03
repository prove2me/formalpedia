-- Prove2me | Theorems.hex_7d.hex_ce.Thm_Formalism_L2_Col_card_submodulePairs_symm_of
-- name    : Formalism.L2.Col.card_submodulePairs_symm_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:32:23.220562+00:00
-- url     : https://prove2.me/theorems/7dceee37-e2f0-5fd1-914b-9212571f4249
-- title:
--   Col: card submodule Pairs symm of
-- statement:
--   The Col construction uses the card submodule Pairs symm of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardPathsEqSubmodulePairs.lean#L105-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardPathsEqSubmodulePairs.lean#L105-L257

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] (Q : HeightOneSpectrum (𝓞 E))

theorem Formalism.L2.Col.card_submodulePairs_symm_of {X : Type} [AddCommGroup X] [Module (𝓞 E) X] [Finite X] {i j : ℕ}
    (hY : (submoduleChainSet Q X i j).Nonempty) : Nat.card (submoduleChainSet Q X i j) = Nat.card (submoduleChainSet Q X j i) := by sorry
