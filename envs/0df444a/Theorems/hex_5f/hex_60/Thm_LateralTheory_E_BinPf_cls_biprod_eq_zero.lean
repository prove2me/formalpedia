-- Prove2me | Theorems.hex_5f.hex_60.Thm_LateralTheory_E_BinPf_cls_biprod_eq_zero
-- name    : LateralTheory.E.BinPf.cls_biprod_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:58:11.683231+00:00
-- url     : https://prove2.me/theorems/5f604bc3-9a7c-5f64-b1a8-e697619f4deb
-- title:
--   Bin Pf: cls biprod eq zero
-- statement:
--   The Bin Pf construction uses the cls biprod eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ClsBiprodEqZero.lean#L11-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ClsBiprodEqZero.lean#L11-L28

import Definitions.hex_3c.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_ProdAcycPf
import Definitions.hex_4a.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_ClsBiprodEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.BinPf
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

theorem LateralTheory.E.BinPf.cls_biprod_eq_zero {K₁ K₂ L : CochainComplex C ℤ} {n : ℤ} (x : CohomologyClass (K₁ ⊞ K₂) L n)
    (h₁ : cpre (Cocycle.ofHom (biprod.inl : K₁ ⟶ K₁ ⊞ K₂)) L n n (zero_add n) x = 0)
    (h₂ : cpre (Cocycle.ofHom (biprod.inr : K₂ ⟶ K₁ ⊞ K₂)) L n n (zero_add n) x = 0) : x = 0 := by sorry
