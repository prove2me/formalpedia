-- Prove2me | Theorems.hex_64.hex_e8.Thm_GlobalTheory_LocM_Per_exists_isBiTriv
-- name    : GlobalTheory.LocM.Per.exists_isBiTriv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T08:10:51.52548+00:00
-- url     : https://prove2.me/theorems/64e89ffc-8908-59db-a852-bd7ab917ccf2
-- title:
--   Per: exists is Bi Triv
-- statement:
--   The Per construction uses the exists is Bi Triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsUnitOfNorm.lean#L284-L432
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsUnitOfNorm.lean#L284-L432

import Mathlib
import Definitions.hex_cb.hex_ca.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_SubsingletonOfLeOne
import Definitions.hex_63.hex_52.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_KerMemAbLocus
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5e.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsUnitOfNorm
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open Formalism.MainNotions.DIV.Cons (SCF intO)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Per
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {D : DegPre R}
  {C : Type} [NormedField C] [IsUltrametricDist C]

theorem GlobalTheory.LocM.Per.exists_isBiTriv {O : Type} [Ring O] [StarRing O] [Module O D.X] (oa : D.OAct O) (hD : D.TauBimult)
    (g : R →+* intO C) (hex : ∀ χ, ∃ r, PsiCoord D χ r) (hne : ∀ χ r, PsiCoord D χ r → g r ≠ 0)
    (t : D.X → D.X → Cˣ) (hs : ∀ a b, t a b = t b a) (hm : ∀ a a' b, t (a + a') b = t a b * t a' b)
    (hb : ∀ (x : O) a b, t (x • a) b = t a (star x • b))
    (hn : ∀ a b r₁ r₂ r₃, PsiCoord D (a + b) r₁ → PsiCoord D a r₂ → PsiCoord D b r₃ →
      ‖(g r₁ : C)‖ = ‖(t a b : C)‖ * ‖(g r₂ : C)‖ * ‖(g r₃ : C)‖) :
    ∃ e : ∀ a b, BiGen D (Over.mk (spMap g)) a b, IsBiTriv oa e ∧ ∀ a b, IsTauVal g (e a b) (t a b) := by sorry
