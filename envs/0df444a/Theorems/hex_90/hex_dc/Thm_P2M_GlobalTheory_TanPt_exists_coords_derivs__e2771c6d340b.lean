-- Prove2me | Theorems.hex_90.hex_dc.Thm_P2M_GlobalTheory_TanPt_exists_coords_derivs__e2771c6d340b
-- name    : P2M_GlobalTheory_TanPt_exists_coords_derivs__e2771c6d340b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:58:16.876485+00:00
-- url     : https://prove2.me/theorems/90dc06ea-d1c4-52ba-bed2-36c2cd8b0a33
-- title:
--   P2 M Global Theory Tan Pt exists coords derivs  e2771c6d340b: P2 M Global Theory Tan Pt exists coords derivs  e2771c6d340b
-- statement:
--   The P2 M Global Theory Tan Pt exists coords derivs  e2771c6d340b construction uses the P2 M Global Theory Tan Pt exists coords derivs  e2771c6d340b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFirstOrderTangentPointSmooth.lean#L18-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFirstOrderTangentPointSmooth.lean#L18-L46

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_22.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTangentVectorsFunctionsInvertibleDerivs
import Definitions.hex_ca.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFirstOrderTangentPointSmooth
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM GlobalTheory.SiegLev GlobalTheory.SiegelTor GlobalTheory.TangentOrigin
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.TanPt

theorem P2M_GlobalTheory_TanPt_exists_coords_derivs__e2771c6d340b {k A : Type} [CommRing k] [CommRing A] {α : k →+* A} {D : ℕ}
    (h : α.IsStandardSmoothOfRelativeDimension D) :
    ∃ (x : Fin D → A) (d : Fin D → A →+ A),
      (∀ c a b, d c (a * b) = a * d c b + b * d c a) ∧
      (∀ a c, d c (x a) = if a = c then 1 else 0) ∧ ∀ c r, d c (α r) = 0 := by sorry

alias «GlobalTheory».«TanPt».«exists_coords_derivs'» := P2M_GlobalTheory_TanPt_exists_coords_derivs__e2771c6d340b
