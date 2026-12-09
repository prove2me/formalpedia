-- Prove2me | Theorems.hex_c6.hex_10.Thm_Formalism_MainNotions_Proposition5Numerics_lowest_weight_le_smul_nonzero
-- name    : Formalism.MainNotions.Proposition5Numerics.lowest_weight_le_smul_nonzero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:07:44.798949+00:00
-- url     : https://prove2.me/theorems/c610e428-ec98-5ba2-8e56-1d0262e92c22
-- title:
--   Proposition5 Numerics: lowest weight le smul nonzero
-- statement:
--   The Proposition5 Numerics construction uses the lowest weight le smul nonzero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/LowestWeightCNonpos.lean#L146-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/LowestWeightCNonpos.lean#L146-L149

import Definitions.hex_2b.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDefs
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_44.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LowestWeightCNonpos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {O : Type} [CommRing O] [IsDomain O] {ι : Type} {n : ℕ} [NeZero n]

theorem Formalism.MainNotions.Proposition5Numerics.lowest_weight_le_smul_nonzero (LL : Letters ι) (S : Set ι) (c : O) (hc : c ≠ 0) (x : MvPolynomial (ι × Fin n) O) :
    lam1S LL S x ≤ lam1S LL S (c • x) := by sorry
