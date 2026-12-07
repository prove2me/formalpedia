-- Prove2me | Theorems.hex_d4.hex_db.Thm_GlobalTheory_T_isProper_smoothConnGroup_of_many_torsion_charP
-- name    : GlobalTheory.T.isProper_smoothConnGroup_of_many_torsion_charP
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T23:10:34.377498+00:00
-- url     : https://prove2.me/theorems/d4dbd8e3-8daa-571f-9503-538a812e5650
-- title:
--   T: is Proper smooth Conn Group of many torsion char P
-- statement:
--   The T construction uses the is Proper smooth Conn Group of many torsion char P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsProperSmoothConnGroupOfManyTorsionCharPStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsProperSmoothConnGroupOfManyTorsionCharPStatement.lean#L11-L12

import Mathlib
import Definitions.hex_57.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperSmoothConnGroupOfManyTorsionCharP
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_5e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperSmoothConnGroupOfManyTorsionCharPStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isProper_smoothConnGroup_of_many_torsion_charP : ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (G : Over (Sp k)) [GrpObj G], GlobalTheory.SS.SmConn G → ∀ g : ℕ, SmoothOfRelativeDimension g G.hom → ∀ m : ℕ, (m : k) ≠ 0 → ∀ s : Finset (𝟙_ (Over (Sp k)) ⟶ G), (∀ x ∈ s, x ^ m = 1) → m ^ (2 * g) < m * s.card → IsProper G.hom := by sorry
