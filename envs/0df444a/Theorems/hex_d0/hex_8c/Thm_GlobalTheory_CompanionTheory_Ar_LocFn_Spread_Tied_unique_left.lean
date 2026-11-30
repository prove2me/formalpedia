-- Prove2me | Theorems.hex_d0.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Spread_Tied_unique_left
-- name    : GlobalTheory.CompanionTheory.Ar.LocFn.Spread.Tied.unique_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:51:50.001374+00:00
-- url     : https://prove2.me/theorems/d08ca93f-1619-5f45-a8e7-19581f182377
-- title:
--   Tied: unique left
-- statement:
--   The Tied construction uses the unique left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FramePointMultiplicityCompat.lean#L184-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FramePointMultiplicityCompat.lean#L184-L191

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_89.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EigenBasisIffTangentBasis
import Definitions.hex_eb.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsTangentVectorBasisAtPointBaseChange
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_30.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_PullGt
import Definitions.hex_dd.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointMultiplicityCompat
import Theorems.hex_50.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_SameVec_unique_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFn GlobalTheory.CompanionTheory.Ar.LocFn.Spread
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}

theorem GlobalTheory.CompanionTheory.Ar.LocFn.Spread.Tied.unique_left {Y : Model Xo c β} {B : Type} [CommRing B] {y : Sp B ⟶ Xo.XF c}
    {V₁ V₂ : Sp (DualNumber B) ⟶ Xo.univ.t.G.left} {v' : Sp (DualNumber B) ⟶ Y.t.G.left}
    (h₁ : Tied Y y V₁ v') (h₂ : Tied Y y V₂ v') : V₁ = V₂ := by sorry
