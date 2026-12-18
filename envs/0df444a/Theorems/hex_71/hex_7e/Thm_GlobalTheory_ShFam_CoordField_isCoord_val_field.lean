-- Prove2me | Theorems.hex_71.hex_7e.Thm_GlobalTheory_ShFam_CoordField_isCoord_val_field
-- name    : GlobalTheory.ShFam.CoordField.isCoord_val_field
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-17T21:53:25.007334+00:00
-- url     : https://prove2.me/theorems/717ee32c-fff1-555b-9042-13de92774a29
-- title:
--   Coord Field: is Coord val field
-- statement:
--   The Coord Field construction uses the is Coord val field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagCompactificationSectionWeight.lean#L25-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagCompactificationSectionWeight.lean#L25-L117

import Mathlib
import Definitions.hex_51.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrAtNonneg
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_68.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenframeGenericAffineOpen
import Definitions.hex_9a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationSectionWeight
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_b3.hex_10.Thm_GlobalTheory_ShFam_Descent_BM_evR
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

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

theorem GlobalTheory.ShFam.CoordField.isCoord_val_field : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) (F : Type) [Field F] [NumberField F] (e : F ≃+* c.F) (C : FlagCpt Z e) (ex : Ix Dw → ℤ) (g : Rul Xo c), ex none = 0 → g ∈ AllWt.secZ Xo c ex → ∀ (K : Type) [Field K] [Algebra c.F K] (yC : FrPt Xo c K) (xg : Sp K ⟶ Z.X) (gf : EigFrame Z (algebraMap c.F K) xg), (∀ τ i, ∃ w : Sp (DualNumber K) ⟶ Z.oF.t.G.left, w ≫ Z.oF.t.G.hom = spMap (algebraMap K (DualNumber K)) ≫ AllWt.ptF yC ∧ w ≫ Z.m0.toSABMap.φ = yC.u τ i ∧ w ≫ Z.m.φ = gf.v τ i) → ∀ x : Sp K ⟶ C.Y.X, x ≫ C.π = AllWt.ptF yC ≫ Z.jQ → C.Carries x gf → IsCoord C x gf (fun z => -ex (some z)) (C.val g) (evR Xo c g yC) := by sorry
