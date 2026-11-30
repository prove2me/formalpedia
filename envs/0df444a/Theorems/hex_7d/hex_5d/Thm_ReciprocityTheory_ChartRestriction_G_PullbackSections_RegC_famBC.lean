-- Prove2me | Theorems.hex_7d.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_RegC_famBC
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.RegC.famBC
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T07:26:40.056561+00:00
-- url     : https://prove2.me/theorems/7d5d1993-afe8-502c-8ca7-6e6f6b33a8fd
-- title:
--   Reg C: fam BC
-- statement:
--   The Reg C construction uses the fam BC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/RegUnifC.lean#L54-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/RegUnifC.lean#L54-L87

import Definitions.hex_f2.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamEqZero
import Definitions.hex_39.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsFamRep
import Definitions.hex_8c.hex_25.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_RepsXSt
import Definitions.hex_7d.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_RegUnifC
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.RegC
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.UUA
open ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation
variable {R : Type} [CommRing R] [IsDomain R] (F : Type) [Field F] [Algebra (FractionRing R) F]
variable (D : DegPre R)

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.RegC.famBC (hG : GlobalFnsSt) (k : ℕ) (s : Fam D (FractionRing R) k) :
    ∃ s' : Fam D F k, ∀ α (Z : Scheme.{0}) (r : Z ⟶ (DegPre.BF D F).left) (z : Z) J, Good D.P.L z J →
      sval (s'.s α) r z J = sval (s.s α) (r ≫ (bcA F D).left) z J := by sorry
