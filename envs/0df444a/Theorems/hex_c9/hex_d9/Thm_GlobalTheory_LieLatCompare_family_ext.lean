-- Prove2me | Theorems.hex_c9.hex_d9.Thm_GlobalTheory_LieLatCompare_family_ext
-- name    : GlobalTheory.LieLatCompare.family_ext
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:51:00.338031+00:00
-- url     : https://prove2.me/theorems/c9d94ffc-199c-55bc-849b-bba589b13ccf
-- title:
--   Lie Lat Compare: family ext
-- statement:
--   The Lie Lat Compare construction uses the family ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsTangentChartOfIsUnivChart.lean#L166-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsTangentChartOfIsUnivChart.lean#L166-L184

import Mathlib
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d4.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankLin
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_b0.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_EigenLatticeRankLie
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTangentChartOfIsUnivChart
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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.LieLatCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart GlobalTheory.IndefiniteRowSideFullHecke.EigenLatticeRankLie
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (OAct Host Datum SAB SABMap DetCond LieMult IsLieEigen epsPt epsScale Sp)
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G] {n : ℕ}
  {x : ∀ m : ℕ, sp (R₀ := R) (JetR R (Fin n) m) ⟶ G}
variable {S : Type} [CommRing S] [Algebra R S]

theorem GlobalTheory.LieLatCompare.family_ext {F F' : (Fin n → S) → (sp (R₀ := R) (DualNumber S) ⟶ G)}
    (a : ∀ c c', F (c + c') = F c * F c') (a' : ∀ c c', F' (c + c') = F' c * F' c')
    (s : ∀ (r : S) c, F (r • c) = spMap (scaleOver R r) ≫ F c)
    (s' : ∀ (r : S) c, F' (r • c) = spMap (scaleOver R r) ≫ F' c)
    (h : ∀ c : Fin n → R, F (algebraMap R S ∘ c) = F' (algebraMap R S ∘ c)) (c : Fin n → S) : F c = F' c := by sorry
