-- Prove2me | Theorems.hex_8f.hex_5f.Thm_GroundTheory_Global_IdeleClassLimit_exists_eq_ideleClassNorm_of_abstractSymbol_eq_one
-- name    : GroundTheory.Global.IdeleClassLimit.exists_eq_ideleClassNorm_of_abstractSymbol_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:32:04.199739+00:00
-- url     : https://prove2.me/theorems/8f5f7837-79c2-5cb7-beda-97415388a720
-- title:
--   Idele Class Limit: exists eq idele Class Norm of abstract Symbol eq one
-- statement:
--   The Idele Class Limit construction uses the exists eq idele Class Norm of abstract Symbol eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/RealPlacesQuadratic.lean#L56-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/RealPlacesQuadratic.lean#L56-L76

import Mathlib
import Definitions.hex_85.hex_77.Def_GroundTheory_GlobalFields_GlobalReciprocity_Layers
import Definitions.hex_0c.hex_b8.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlacesQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField GroundTheory.LocalField.Abstract IdeleGroup
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield RationalSymbol CyclotomicSymbol _root_.GroundTheory.Global.Cyclotomic
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]

theorem GroundTheory.Global.IdeleClassLimit.exists_eq_ideleClassNorm_of_abstractSymbol_eq_one {c : IdeleClassGroup K.1}
    (h : abstractSymbol K L c = 1) : ∃ d : IdeleClassGroup L.1, FiniteSubfield.ideleClassNorm hKL.out d = c := by sorry
