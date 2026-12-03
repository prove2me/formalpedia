-- Prove2me | Theorems.hex_5e.hex_34.Thm_Formalism_L2_Col_card_filter_neighbours_eq_paths
-- name    : Formalism.L2.Col.card_filter_neighbours_eq_paths
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:29:59.410162+00:00
-- url     : https://prove2.me/theorems/5e34aa9c-8688-50f6-bd90-f9d12928c573
-- title:
--   Col: card filter neighbours eq paths
-- statement:
--   The Col construction uses the card filter neighbours eq paths property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardFilterNeighboursEqPaths.lean#L42-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardFilterNeighboursEqPaths.lean#L42-L50

import Definitions.hex_1b.hex_1e.Def_Formalism_LocalToGlobal_Columns_WmpNatCardQuotEqPowFinrank
import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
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
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K}
open Classical

theorem Formalism.L2.Col.card_filter_neighbours_eq_paths (c : DecoPts S E n ST SG) (P Q : Ideal (𝓞 E)) (i j : ℕ) (d f : S.D) :
    ((c.nb P i d).filter fun e => f ∈ c.nb Q j e).card = decorationPathCount P Q i j (c.pts d) (c.pts f) := by sorry
