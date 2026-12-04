-- Prove2me | Theorems.hex_b9.hex_19.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_qk
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_qk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:26:35.5636+00:00
-- url     : https://prove2.me/theorems/b919a3d9-5d3f-4faf-b7d2-b20c90bed7ce
-- title:
--   Tor: exists qk
-- statement:
--   The Tor construction uses the exists qk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExistsGenVal.lean#L255-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExistsGenVal.lean#L255-L293

import Definitions.hex_8f.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MoveQkCore
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_f5.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsGenVal
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
variable {y : (TF (R := R) F).left} {J : ((TF (R := R) F).left ⟶ D.P.A.left) → D.P.L.ι} (hJ : Good D.P.L y J)
include hJ

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_qk {n : ℕ} (z : D.X) (b : TF (R := R) F ⟶ D.P.A) (v : D.X → _) (m : Mult (th D y J) (cP D _) b v)
    (hn : ∀ χ, (⟨b, v χ⟩ : Ex (isCub_cubV D.cub (T := TF (R := R) F) hJ) (cP D _ χ)) ^ n = ix (𝟙 _) hJ z χ) :
    ∃ q : QkPt D F n, q.y = z ∧ q.g.b = b ∧ ∀ χ, val (q.g.s χ) (𝟙 _) y J = v χ := by sorry
