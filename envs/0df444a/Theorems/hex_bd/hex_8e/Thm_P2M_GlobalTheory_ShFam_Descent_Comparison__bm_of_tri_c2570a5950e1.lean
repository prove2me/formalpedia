-- Prove2me | Theorems.hex_bd.hex_8e.Thm_P2M_GlobalTheory_ShFam_Descent_Comparison__bm_of_tri_c2570a5950e1
-- name    : P2M_GlobalTheory_ShFam_Descent_Comparison__bm_of_tri_c2570a5950e1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T06:48:59.360575+00:00
-- url     : https://prove2.me/theorems/bd8e2ae1-e436-52b1-b979-e4c6448397d6
-- title:
--   P2 M Global Theory Sh Fam Descent Comparison  bm of tri c2570a5950e1: P2 M Global Theory Sh Fam Descent Comparison  bm of tri c2570a5950e1
-- statement:
--   The P2 M Global Theory Sh Fam Descent Comparison  bm of tri c2570a5950e1 construction uses the P2 M Global Theory Sh Fam Descent Comparison  bm of tri c2570a5950e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MonoSpMapRingOfIntegers.lean#L308-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MonoSpMapRingOfIntegers.lean#L308-L320

import Mathlib
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_da.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorsEigenBasis
import Definitions.hex_57.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFlagModelBaseChangeIntegralFramedPoint
import Definitions.hex_c2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsCombAtGMulVec
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeExistsUniqueOfSamePoint
import Definitions.hex_30.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeByMatricesReflAndComp
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_6c.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UniversalFrameClassifiesFramedPoints
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_ab.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegers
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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.FlagTan
open GlobalTheory GlobalTheory.ShFam
open GlobalTheory.ShFam.Descent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
variable {S T : Type} [CommRing S] [CommRing T]
variable {O : Type} [CommRing O] {β : O →+* c.F} (Z : Model Xo c β)
variable {Z} {xF : Sp S ⟶ Xo.XF c} {x₀ : Sp S ⟶ Xo.X} {x : Sp S ⟶ Z.X}
variable [Algebra c.F S] [Algebra c.F T]

theorem P2M_GlobalTheory_ShFam_Descent_Comparison__bm_of_tri_c2570a5950e1 {P : FrPt Xo c S} {Q : FrPt Xo c T} {φ : c.F →+* S} {φ' : c.F →+* T} {x' : Sp T ⟶ Z.X}
    {f : EigFrame Z φ x} {g : EigFrame Z φ' x'} (hf : Comparison₂ P f) (hg : Comparison₂ Q g) {ψ : S →ₐ[c.F] T}
    (hx : Q.x = spMap ψ.toRingHom ≫ P.x) {t : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Tˣ} (h : f.Tri ψ.toRingHom g t) :
    ∃ u, BM ψ u P Q ∧ ∀ τ i, u (some ⟨τ, i⟩) = t τ i := by sorry

alias «GlobalTheory».«ShFam».«Descent».«Comparison₂».«bm_of_tri» := P2M_GlobalTheory_ShFam_Descent_Comparison__bm_of_tri_c2570a5950e1
