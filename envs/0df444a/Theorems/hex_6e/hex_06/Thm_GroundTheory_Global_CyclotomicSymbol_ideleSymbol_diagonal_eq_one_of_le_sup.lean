-- Prove2me | Theorems.hex_6e.hex_06.Thm_GroundTheory_Global_CyclotomicSymbol_ideleSymbol_diagonal_eq_one_of_le_sup
-- name    : GroundTheory.Global.CyclotomicSymbol.ideleSymbol_diagonal_eq_one_of_le_sup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:21:48.67775+00:00
-- url     : https://prove2.me/theorems/6e06a666-ef32-5e86-8984-59385b2665c4
-- title:
--   Cyclotomic Symbol: idele Symbol diagonal eq one of le sup
-- statement:
--   The Cyclotomic Symbol construction uses the idele Symbol diagonal eq one of le sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/Cyclotomic.lean#L55-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/Cyclotomic.lean#L55-L67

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

theorem GroundTheory.Global.CyclotomicSymbol.ideleSymbol_diagonal_eq_one_of_le_sup (hL : L.1 ≤ K.1 ⊔ maxCyclotomic) (a : K.1ˣ) :
    ideleSymbol K.1 L.1 (diagonal K.1 a) = 1 := by sorry
