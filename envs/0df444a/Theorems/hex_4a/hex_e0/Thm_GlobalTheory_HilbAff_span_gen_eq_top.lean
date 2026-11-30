-- Prove2me | Theorems.hex_4a.hex_e0.Thm_GlobalTheory_HilbAff_span_gen_eq_top
-- name    : GlobalTheory.HilbAff.span_gen_eq_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:59:14.361192+00:00
-- url     : https://prove2.me/theorems/4ae05438-af2c-4622-8232-48ab3d3360bb
-- title:
--   Hilb Aff: span gen eq top
-- statement:
--   The Hilb Aff construction uses the span gen eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertSectionsBasisSpanEqTop.lean#L11-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertSectionsBasisSpanEqTop.lean#L11-L94

import Mathlib
import Definitions.hex_da.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasicIff
import Definitions.hex_7b.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_Affine
import Definitions.hex_d9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSectionsBasisSpanEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
noncomputable section
open GlobalTheory GlobalTheory.HilbAff

theorem GlobalTheory.HilbAff.span_gen_eq_top (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (N r : ℕ)
    (e : Module.Basis (Fin N) A B) (Z : Scheme.{0}) (y : (functor A B r).obj (op Z))
    (W : Z.affineOpens) :
    Submodule.span Γ(Z, W) (Set.range fun j => gen A B y W (e j)) = ⊤ := by sorry
