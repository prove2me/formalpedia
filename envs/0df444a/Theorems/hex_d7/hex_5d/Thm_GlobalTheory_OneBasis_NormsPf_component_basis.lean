-- Prove2me | Theorems.hex_d7.hex_5d.Thm_GlobalTheory_OneBasis_NormsPf_component_basis
-- name    : GlobalTheory.OneBasis.NormsPf.component_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:14:06.551968+00:00
-- url     : https://prove2.me/theorems/d75d097d-f1f3-5d65-8c08-15cdf9df4fdf
-- title:
--   Norms Pf: component basis
-- statement:
--   The Norms Pf construction uses the component basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NormsOfAdapted.lean#L61-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NormsOfAdapted.lean#L61-L79

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_a6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistedPowerSectionBasisBaseChange
import Definitions.hex_ab.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdaptedBasisFourierTermSizesTorusPoint
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_06.hex_23.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TwistBaseChangeOfFinrankSectionsOne
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_cd.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormsOfAdapted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
noncomputable section
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.NormsPf
open GlobalTheory.ZH
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F] {k : ℕ}

theorem GlobalTheory.OneBasis.NormsPf.component_basis (hT : TwistBaseChangeStatement) [IsLocalRing R] [IsNoetherianRing R] (hk : 1 ≤ k) {α : D.X}
    {I : Type} [Fintype I] {β : I → D.SecB k α} (hβ : IsBasisB D β) (s : I → Fam D F k)
    (hs : ∀ i, GeneratorPullback.SecScal D.P.L (DegPre.famφ D F α) (DegPre.famε k) ((s i).s α)
      (D.famφB α) (DegPre.famε k) (β i) (DegPre.prB D F).left 1)
    (b : LB.Sec (LB.LinComb D.P.L (DegPre.famφ D F α) (DegPre.famε k))) :
    ∃! a : I → F, b = (∑ i, a i • s i).s α := by sorry
