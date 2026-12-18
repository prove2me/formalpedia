-- Prove2me | Theorems.hex_b1.hex_2d.Thm_GlobalTheory_LieFilt_grCond_tanMat_of_inGr
-- name    : GlobalTheory.LieFilt.grCond_tanMat_of_inGr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T23:20:59.156773+00:00
-- url     : https://prove2.me/theorems/b12d8037-3389-5c3d-99d2-b2b790879744
-- title:
--   Lie Filt: gr Cond tan Mat of in Gr
-- statement:
--   The Lie Filt construction uses the gr Cond tan Mat of in Gr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalNonarchimedeanPoint.lean#L53-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalNonarchimedeanPoint.lean#L53-L180

import Mathlib
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUniOne
import Definitions.hex_36.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentFrameAtIntegralPoint
import Definitions.hex_74.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfIsGrpPullback
import Definitions.hex_76.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalNonarchimedeanPoint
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
open NumberField CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.TrueGeo
open GlobalTheory.LieVB (omega)
open GlobalTheory.LocM (tanEv)
open Formalism.MainNotions.DIV.Cons (intO)
open scoped Classical
open GlobalTheory.LieFilt
open GlobalTheory GlobalTheory.LieFilt
open ReciprocityTheory.ChartRestriction.G.PullbackSections MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.LieFilt.grCond_tanMat_of_inGr : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    {Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}
    {Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l} {c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l} {Oz : Type} [CommRing Oz]
    {β : Oz →+* c.F} (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] (φ : c.F →+* C)
    (xO : Sp ↥(intO C) ⟶ Z.X) (x : Sp C ⟶ Z.X), spMap (intO C).subtype ≫ xO = x →
    ∀ {g : ℕ} (ch : VB.Chart (omega Z.t.G) g), ⊤ ≤ xO ⁻¹ᵁ ch.U →
    ∀ {r : (E →+* ℂ) → ℕ} (u : ∀ τ, Fin (r τ) → (Sp (DualNumber C) ⟶ Z.t.G.left)), (∀ τ, IsEigBasis Z φ x τ (u τ)) →
    (∀ τ w, IsEigTan Z φ x τ w →
      ((∃ a : Fin (r τ) → C, (∀ i, ‖a i‖ ≤ 1) ∧ IsCombAtG Z.t x (u τ) a w) ↔ InGr Z φ x (latDR Z.t x) τ w)) →
    ∀ P : Matrix (Fin g) (Σ τ, Fin (r τ)) C, IsTanMat Z x ch (fun s : Σ τ, Fin (r τ) => u s.1 s.2) P →
    GrCond (fun s : Σ τ, Fin (r τ) => (Fintype.equivFin (E →+* ℂ) s.1 : ℕ)) P := by sorry
