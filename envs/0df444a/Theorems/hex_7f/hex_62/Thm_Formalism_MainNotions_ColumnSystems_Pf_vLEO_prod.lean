-- Prove2me | Theorems.hex_7f.hex_62.Thm_Formalism_MainNotions_ColumnSystems_Pf_vLEO_prod
-- name    : Formalism.MainNotions.ColumnSystems.Pf.vLEO_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:24:17.707384+00:00
-- url     : https://prove2.me/theorems/7f62e069-66b9-5ad6-b767-eab2af1d16df
-- title:
--   Pf: v LEO prod
-- statement:
--   The Pf construction uses the v LEO prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PairLift.lean#L84-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PairLift.lean#L84-L100

import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Definitions.hex_e0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory

theorem Formalism.MainNotions.ColumnSystems.Pf.vLEO_prod {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ} {w : O} (hw : Irreducible w)
    (h2 : w ^ 2 = (p : O)) {ι : Type} (s : Finset ι) (z : ι → O) (D : ι → ℝ)
    (h : ∀ i ∈ s, z i ≠ 0 ∧ vLEO p (z i) (D i)) : (∏ i ∈ s, z i) ≠ 0 ∧ vLEO p (∏ i ∈ s, z i) (∑ i ∈ s, D i) := by sorry
