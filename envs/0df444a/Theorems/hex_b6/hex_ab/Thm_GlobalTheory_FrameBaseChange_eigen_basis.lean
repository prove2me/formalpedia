-- Prove2me | Theorems.hex_b6.hex_ab.Thm_GlobalTheory_FrameBaseChange_eigen_basis
-- name    : GlobalTheory.FrameBaseChange.eigen_basis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:46:52.441021+00:00
-- url     : https://prove2.me/theorems/b6abd419-573b-479e-97e4-4e00842315ce
-- title:
--   Frame Base Change: eigen basis
-- statement:
--   The Frame Base Change construction uses the eigen basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FrameBaseChangeEigenBasis.lean#L158-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FrameBaseChangeEigenBasis.lean#L158-L219

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
import Definitions.hex_1c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBaseChangeEigenBasis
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FrameBaseChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
variable {T : Type} [CommRing T] {x : Sp T ⟶ Xo.X}

theorem GlobalTheory.FrameBaseChange.eigen_basis (c : Coeff l) [Algebra c.F T] (U : Lt1 Dw → (tEps x ⟶ Xo.univ.t.G))
    (hU : ∀ k, IsTanAt x (U k).left) (hE : ∀ k, IsEigAt c k.1 (U k).left)
    (hb : ∀ W : tEps x ⟶ Xo.univ.t.G, IsTanAt x W.left → ∃! a : Lt1 Dw → T, ∏ k, epsEnd x (a k) ≫ U k = W)
    (τ : E →+* ℂ) (W : tEps x ⟶ Xo.univ.t.G) (hW : IsTanAt x W.left) (hWE : IsEigAt c τ W.left) :
    ∃! a : Fin (Dw.mult τ) → T, ∏ i, epsEnd x (a i) ≫ U ⟨τ, i⟩ = W := by sorry
