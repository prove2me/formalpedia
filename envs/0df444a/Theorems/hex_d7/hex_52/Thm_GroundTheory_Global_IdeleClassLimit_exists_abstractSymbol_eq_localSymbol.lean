-- Prove2me | Theorems.hex_d7.hex_52.Thm_GroundTheory_Global_IdeleClassLimit_exists_abstractSymbol_eq_localSymbol
-- name    : GroundTheory.Global.IdeleClassLimit.exists_abstractSymbol_eq_localSymbol
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:47:22.941143+00:00
-- url     : https://prove2.me/theorems/d7520432-cda2-5916-ad43-8583037f09c9
-- title:
--   Idele Class Limit: exists abstract Symbol eq local Symbol
-- statement:
--   The Idele Class Limit construction uses the exists abstract Symbol eq local Symbol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/FinitePlaces.lean#L177-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/FinitePlaces.lean#L177-L232

import Mathlib
import Definitions.hex_85.hex_77.Def_GroundTheory_GlobalFields_GlobalReciprocity_Layers
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_fb.hex_87.Def_GroundTheory_GlobalFields_GlobalReciprocity_DegreeLift
import Definitions.hex_49.hex_ce.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_PowInvariant
import Definitions.hex_5d.hex_1b.Def_GroundTheory_GlobalFields_GlobalReciprocity_FinitePlaces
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
open IsDedekindDomain NumberField IntermediateField GroundTheory.LocalField.Abstract IdeleGroup SemiLocal
open scoped Pointwise GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield _root_.GroundTheory.Global.Cyclotomic ProfiniteInteger
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [hN : (L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]
  [IsMulCommutative (L.1 ≃ₐ[K.1] L.1)]

theorem GroundTheory.Global.IdeleClassLimit.exists_abstractSymbol_eq_localSymbol (P : Ideal (𝓞 ℚ̄)) [P.IsPrime] (hP : P ≠ ⊥)
    (s : Gal(ℚ̄/ℚ)) (hsK : s ∈ K.1.fixingSubgroup) (hsP : s ∈ MulAction.stabilizer Gal(ℚ̄/ℚ) P)
    (hh : ∀ q : Nat.Primes, toPadicInt q (Multiplicative.toAdd (degree s)) ≠ 0) :
    ∃ y : ((FiniteSubfield.placeBelow P hP K).adicCompletion K.1)ˣ,
      abstractSymbol K L (IdeleClassGroup.mk K.1 (finiteEmbedding _ y)) =
        Abelianization.of (restrictHom (E := L) (⟨s, hsK⟩ : K.1.fixingSubgroup)) ∧
      localSymbol L.1 _ y = restrictHom (E := L) (⟨s, hsK⟩ : K.1.fixingSubgroup) := by sorry
