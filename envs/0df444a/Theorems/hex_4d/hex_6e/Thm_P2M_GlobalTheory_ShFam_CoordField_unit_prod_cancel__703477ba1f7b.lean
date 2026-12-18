-- Prove2me | Theorems.hex_4d.hex_6e.Thm_P2M_GlobalTheory_ShFam_CoordField_unit_prod_cancel__703477ba1f7b
-- name    : P2M_GlobalTheory_ShFam_CoordField_unit_prod_cancel__703477ba1f7b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:52:40.73642+00:00
-- url     : https://prove2.me/theorems/4d6e944c-384d-521e-913f-9fb8b787b9d6
-- title:
--   P2 M Global Theory Sh Fam Coord Field unit prod cancel  703477ba1f7b: P2 M Global Theory Sh Fam Coord Field unit prod cancel  703477ba1f7b
-- statement:
--   The P2 M Global Theory Sh Fam Coord Field unit prod cancel  703477ba1f7b construction uses the P2 M Global Theory Sh Fam Coord Field unit prod cancel  703477ba1f7b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagCompactificationSectionWeight.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagCompactificationSectionWeight.lean#L20-L23

import Mathlib
import Definitions.hex_51.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrAtNonneg
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_68.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenframeGenericAffineOpen
import Definitions.hex_9a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationSectionWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open AlgebraicGeometry CategoryTheory
open GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open CategoryTheory.Limits
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.CoordField

theorem P2M_GlobalTheory_ShFam_CoordField_unit_prod_cancel__703477ba1f7b {K ι : Type} [CommRing K] [Fintype ι] (t : ι → Kˣ) (n : ι → ℤ) (a : K) :
    ((∏ z, t z ^ n z : Kˣ) : K) * a * ((∏ z, t z ^ (-n z) : Kˣ) : K) = a := by sorry

alias «GlobalTheory».«ShFam».«CoordField».«unit_prod_cancel'» := P2M_GlobalTheory_ShFam_CoordField_unit_prod_cancel__703477ba1f7b
