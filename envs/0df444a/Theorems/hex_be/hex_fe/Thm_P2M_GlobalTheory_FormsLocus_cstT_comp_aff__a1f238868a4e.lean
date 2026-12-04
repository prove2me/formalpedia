-- Prove2me | Theorems.hex_be.hex_fe.Thm_P2M_GlobalTheory_FormsLocus_cstT_comp_aff__a1f238868a4e
-- name    : P2M_GlobalTheory_FormsLocus_cstT_comp_aff__a1f238868a4e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:01:44.612259+00:00
-- url     : https://prove2.me/theorems/befe74c2-22d8-5c00-a542-984fdbf23af3
-- title:
--   P2 M Global Theory Forms Locus cst T comp aff  a1f238868a4e: P2 M Global Theory Forms Locus cst T comp aff  a1f238868a4e
-- statement:
--   The P2 M Global Theory Forms Locus cst T comp aff  a1f238868a4e construction uses the P2 M Global Theory Forms Locus cst T comp aff  a1f238868a4e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordinatePolynomialsFormMemKernelDifferential.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordinatePolynomialsFormMemKernelDifferential.lean#L12-L19

import Mathlib
import Definitions.hex_a3.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecOfSpec
import Definitions.hex_91.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordinatePolynomialsFormMemKernelDifferential
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
open GlobalTheory GlobalTheory.FormsLocus

theorem P2M_GlobalTheory_FormsLocus_cstT_comp_aff__a1f238868a4e {Rg : Type} [CommRing Rg] {T : Scheme.{0}} {n : ℕ}
    (g : T ⟶ Sp (MvPolynomial (Fin n) Rg)) (r : Rg) :
    cstT (g ≫ affπ Rg n) r = ringOf g (MvPolynomial.C r) := by sorry

alias «GlobalTheory».«FormsLocus».«cstT_comp_affπ» := P2M_GlobalTheory_FormsLocus_cstT_comp_aff__a1f238868a4e
