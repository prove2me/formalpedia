-- Prove2me | Theorems.hex_7d.hex_8c.Thm_GroundTheory_Global_CyclotomicSymbol_restrictHom_eq_ideleSymbol_of_le_sup
-- name    : GroundTheory.Global.CyclotomicSymbol.restrictHom_eq_ideleSymbol_of_le_sup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:21:53.767477+00:00
-- url     : https://prove2.me/theorems/7d8c5c2a-7676-53c5-bf60-114783ae242d
-- title:
--   Cyclotomic Symbol: restrict Hom eq idele Symbol of le sup
-- statement:
--   The Cyclotomic Symbol construction uses the restrict Hom eq idele Symbol of le sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/Cyclotomic.lean#L69-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/Cyclotomic.lean#L69-L85

import Mathlib
import Definitions.hex_23.hex_d9.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicImage
import Definitions.hex_08.hex_97.Def_GroundTheory_GlobalFields_NormResidueSymbol_Cyclotomic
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
open NumberField IntermediateField IdeleGroup
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
open FiniteSubfield RationalSymbol _root_.GroundTheory.Global.Cyclotomic
variable (K L : FiniteSubfield) [Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]
variable [IsMulCommutative (L.1 ≃ₐ[K.1] L.1)]

theorem GroundTheory.Global.CyclotomicSymbol.restrictHom_eq_ideleSymbol_of_le_sup (hL : L.1 ≤ K.1 ⊔ maxCyclotomic)
    (g : K.1.fixingSubgroup) (x : IdeleGroup K.1)
    (hg : cycRestrict (g : ℚ̄ ≃ₐ[ℚ] ℚ̄) = cycSymbol K (IdeleClassGroup.mk K.1 x)) :
    restrictHom (E := L) g = ideleSymbol K.1 L.1 x := by sorry
