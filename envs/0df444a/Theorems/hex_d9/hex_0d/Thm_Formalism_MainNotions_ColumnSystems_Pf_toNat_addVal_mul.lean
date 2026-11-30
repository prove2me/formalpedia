-- Prove2me | Theorems.hex_d9.hex_0d.Thm_Formalism_MainNotions_ColumnSystems_Pf_toNat_addVal_mul
-- name    : Formalism.MainNotions.ColumnSystems.Pf.toNat_addVal_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:17:13.583125+00:00
-- url     : https://prove2.me/theorems/d90d78c9-a871-5de9-a5c6-291ebdd436db
-- title:
--   Pf: to Nat add Val mul
-- statement:
--   The Pf construction uses the to Nat add Val mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TotalDegreeEplus.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TotalDegreeEplus.lean#L14-L21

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
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.ColumnSystems.Pf.toNat_addVal_mul {a b : O} (ha : a ≠ 0) (hb : b ≠ 0) :
    (IsDiscreteValuationRing.addVal O (a * b)).toNat =
      (IsDiscreteValuationRing.addVal O a).toNat + (IsDiscreteValuationRing.addVal O b).toNat := by sorry
