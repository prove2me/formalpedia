-- Prove2me | Theorems.hex_ad.hex_7b.Thm_Formalism_MainNotions_ColumnSystems_Pf_finrank_segLat
-- name    : Formalism.MainNotions.ColumnSystems.Pf.finrank_segLat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:11:44.839323+00:00
-- url     : https://prove2.me/theorems/ad7bd5d8-bf62-48f9-8d87-0f782d86e130
-- title:
--   Pf: finrank seg Lat
-- statement:
--   The Pf construction uses the finrank seg Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TotalDegreeEplus.lean#L263-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TotalDegreeEplus.lean#L263-L317

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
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
open Formalism.MainNotions.G MvPolynomial
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {s : ℕ}
open Classical

theorem Formalism.MainNotions.ColumnSystems.Pf.finrank_segLat (p r : ℕ) [NeZero r] (S : SegData s) (aTop : Fin s → ℕ) (aPlus : ℕ) (m : ℝ)
    (hfin : {b : SegBlock s r | Kept p r S aTop b}.Finite) :
    Module.finrank O (segLat O p r S aTop aPlus m) = segRank O p r S aTop aPlus m := by sorry
