-- Prove2me | Theorems.hex_c2.hex_20.Thm_Formalism_L2_Col_card_comap_mkQ
-- name    : Formalism.L2.Col.card_comap_mkQ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:32:12.594607+00:00
-- url     : https://prove2.me/theorems/c2205e74-f0f0-573a-bc23-0e572ea2a815
-- title:
--   Col: card comap mk Q
-- statement:
--   The Col construction uses the card comap mk Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardPathsEqSubmodulePairs.lean#L80-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardPathsEqSubmodulePairs.lean#L80-L99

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

theorem Formalism.L2.Col.card_comap_mkQ {M : Type} [AddCommGroup M] [Module (𝓞 E) M] (p : Submodule (𝓞 E) M)
    (W : Submodule (𝓞 E) (M ⧸ p)) : Nat.card (W.comap p.mkQ) = Nat.card p * Nat.card W := by sorry
