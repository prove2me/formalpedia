-- Prove2me | Theorems.hex_b8.hex_17.Thm_P2M_GlobalTheory_BoxFamily_delta__pr_9a963b6790ce
-- name    : P2M_GlobalTheory_BoxFamily_delta__pr_9a963b6790ce
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T06:50:52.298125+00:00
-- url     : https://prove2.me/theorems/b817cf77-cad9-5d16-9fe1-871bb10f1f3c
-- title:
--   P2 M Global Theory Box Family delta  pr 9a963b6790ce: P2 M Global Theory Box Family delta  pr 9a963b6790ce
-- statement:
--   The P2 M Global Theory Box Family delta  pr 9a963b6790ce construction uses the P2 M Global Theory Box Family delta  pr 9a963b6790ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsBoxPullGen.lean#L174-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsBoxPullGen.lean#L174-L182

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxFamily
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D' D : DegPre R} (pD : IsPowDeg D' D j)
  (F : Type) [Field F] [Algebra (FractionRing R) F]

theorem P2M_GlobalTheory_BoxFamily_delta__pr_9a963b6790ce (k : ℕ) (α mu : D'.X) (i : Fin j) (a : Fin 4 ⊕ Fin 4) :
    DegPre.deltaφ D' F k α mu a ≫ (pD.pw.pr i).left =
      prB pD F i ≫ DegPre.deltaφ D F k (pD.xe α i) (pD.xe mu i) a := by sorry

alias «GlobalTheory».«BoxFamily».«deltaφ_pr» := P2M_GlobalTheory_BoxFamily_delta__pr_9a963b6790ce
