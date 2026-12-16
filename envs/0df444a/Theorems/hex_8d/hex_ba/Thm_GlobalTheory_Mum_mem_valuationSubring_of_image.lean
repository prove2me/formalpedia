-- Prove2me | Theorems.hex_8d.hex_ba.Thm_GlobalTheory_Mum_mem_valuationSubring_of_image
-- name    : GlobalTheory.Mum.mem_valuationSubring_of_image
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:20:58.738601+00:00
-- url     : https://prove2.me/theorems/8dba2df8-6863-5fb3-90f8-db0ff9f21e1b
-- title:
--   Mum: mem valuation Subring of image
-- statement:
--   The Mum construction uses the mem valuation Subring of image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartValueMemDominatingValuationSubring.lean#L15-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartValueMemDominatingValuationSubring.lean#L15-L34

import Mathlib
import Definitions.hex_c1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValEq
import Definitions.hex_9b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageGenericBaseChangeModificatio
import Definitions.hex_89.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedDominatingDvrClosedFibrePointIsTraitStatement
import Definitions.hex_0b.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValueMemRangeOfAgreeTraitExtensionStatement
import Definitions.hex_78.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValueMemDominatingValuationSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.mem_valuationSubring_of_image : ∀ (F : Type) [Field F] (V : ValuationSubring F) (T : Type) [CommRing T] [IsLocalRing T] (g : V →+* T), IsLocalHom g → ∀ (W' : Type) [CommRing W'] [IsDomain W'] [IsLocalRing W'] (io : T →+* W'), Function.Injective io → io.Finite → ∀ (Ω : Type) [Field Ω] (iF : F →+* Ω) (e : W' →+* Ω), Function.Injective e → (∀ v : V, iF v = e (io (g v))) → ∀ (y : F) (w : W'), iF y = e w → y ∈ V := by sorry
