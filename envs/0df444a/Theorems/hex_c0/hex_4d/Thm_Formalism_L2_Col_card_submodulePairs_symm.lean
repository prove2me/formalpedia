-- Prove2me | Theorems.hex_c0.hex_4d.Thm_Formalism_L2_Col_card_submodulePairs_symm
-- name    : Formalism.L2.Col.card_submodulePairs_symm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:32:22.283906+00:00
-- url     : https://prove2.me/theorems/c04d1b98-f80c-588d-a223-2c0bfd16fe6b
-- title:
--   Col: card submodule Pairs symm
-- statement:
--   The Col construction uses the card submodule Pairs symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardPathsEqSubmodulePairs.lean#L259-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardPathsEqSubmodulePairs.lean#L259-L266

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

theorem Formalism.L2.Col.card_submodulePairs_symm (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Finite X] (i j : ℕ) :
    Nat.card (submoduleChainSet Q X i j) = Nat.card (submoduleChainSet Q X j i) := by sorry
