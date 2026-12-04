-- Prove2me | Theorems.hex_b1.hex_83.Thm_GroundTheory_Global_IdeleClassLimit_normTateZero_normClass
-- name    : GroundTheory.Global.IdeleClassLimit.normTateZero_normClass
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:22:34.246708+00:00
-- url     : https://prove2.me/theorems/b18372eb-bb3d-5332-97f1-82f499156a3a
-- title:
--   Idele Class Limit: norm Tate Zero norm Class
-- statement:
--   The Idele Class Limit construction uses the norm Tate Zero norm Class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/NormSquare.lean#L54-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/NormSquare.lean#L54-L62

import Mathlib
import Definitions.hex_b8.hex_f1.Def_GroundTheory_GlobalFields_GlobalReciprocity_InfKerDegreeLeOfLeSupZhatField
import Definitions.hex_47.hex_2a.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Functoriality
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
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
open NumberField IntermediateField GroundTheory.LocalField.Abstract
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield
variable {K L K' L' : FiniteSubfield} [hKL : Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal] [hKL' : Fact (K' ≤ L')]
  [(L'.1.fixingSubgroup.subgroupOf K'.1.fixingSubgroup).Normal]
omit [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]
  [(L'.1.fixingSubgroup.subgroupOf K'.1.fixingSubgroup).Normal]

theorem GroundTheory.Global.IdeleClassLimit.normTateZero_normClass (hK : K ≤ K') (hL : L ≤ L') (c : IdeleClassGroup K'.1) :
    normTateZero (openSubgroup_le hK) (openSubgroup_le hL) (openSubgroup_le hKL'.out)
        (openSubgroup_le hKL.out) (normClass K' L' c) =
      normClass K L (FiniteSubfield.ideleClassNorm hK c) := by sorry
