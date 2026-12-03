-- Prove2me | Theorems.hex_c6.hex_53.Thm_Formalism_L2_Col_one_lt_card_residue
-- name    : Formalism.L2.Col.one_lt_card_residue
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:57:05.882875+00:00
-- url     : https://prove2.me/theorems/c6538253-afd5-5b28-bf74-e334f92c0549
-- title:
--   Col: one lt card residue
-- statement:
--   The Col construction uses the one lt card residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardPathsEqSubmodulePairs.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardPathsEqSubmodulePairs.lean#L13-L20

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

theorem Formalism.L2.Col.one_lt_card_residue : 1 < Nat.card (𝓞 E ⧸ Q.asIdeal) := by sorry
