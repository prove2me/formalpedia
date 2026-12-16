-- Prove2me | Theorems.hex_d9.hex_b4.Thm_GlobalTheory_ShFam_Hor_TwoMarkings_linearIndependent_dirs
-- name    : GlobalTheory.ShFam.Hor.TwoMarkings.linearIndependent_dirs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:34:53.351551+00:00
-- url     : https://prove2.me/theorems/d9b4d6e7-1127-52a1-b9a3-561b80b4231c
-- title:
--   Two Markings: linear Independent dirs
-- statement:
--   The Two Markings construction uses the linear Independent dirs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwoMarkingsDifferByLevelIsometry.lean#L23-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwoMarkingsDifferByLevelIsometry.lean#L23-L61

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_b3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrPtOfEigFrame
import Definitions.hex_ec.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExponentialDerivativeAtZeroIsTangent
import Definitions.hex_a5.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsCombAtIffIsDerivAt0
import Definitions.hex_6e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0CompLinear
import Definitions.hex_3b.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsEigAtIffOfIsDerivAt0
import Definitions.hex_99.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UniformizationPeriodLatticeChange
import Definitions.hex_29.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsInvariantNatLengthLattice
import Definitions.hex_38.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMarkingsDifferByLevelIsometry
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Matrix CategoryTheory.Obj Topology
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.TwoMarkings
open GlobalTheory.ShFam.OpenReg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {σ : c.F →+* ℂ} {g : ℕ} {e : Fin g ≃ Letter Dw} {Fu : Fam Xo c σ e} {a : CxFr Z σ}

theorem GlobalTheory.ShFam.Hor.TwoMarkings.linearIndependent_dirs {i : Fin Fu.n} {P : (Fu.Di i).La →+ (Fin g → ℂ)} {W : Letter Dw → Fin g → ℂ}
    {y : Sp ℂ ⟶ Xo.XF c} (hP : IsPeriod (Fu.Di i) (fun j => Formalism.L2.PjFree.relab c σ (e j).1) P)
    (hy : y ≫ pullback.fst _ _ = Fu.u i P) (hj : y ≫ Z.jQ = a.1.1)
    {v₀ : Letter Dw → (Sp (DualNumber ℂ) ⟶ Z.oF.t.G.left)}
    (h1 : ∀ z, v₀ z ≫ Z.oF.t.G.hom = spMap (algebraMap ℂ (DualNumber ℂ)) ≫ y)
    (h2 : ∀ z, v₀ z ≫ Z.m.φ = a.2.v z.1 z.2)
    (h3 : ∀ z, IsDerivAt0 (fun w => (Fu.ex i P w).left) (W z) (v₀ z ≫ Z.m0.toSABMap.φ)) :
    LinearIndependent ℂ W := by sorry
