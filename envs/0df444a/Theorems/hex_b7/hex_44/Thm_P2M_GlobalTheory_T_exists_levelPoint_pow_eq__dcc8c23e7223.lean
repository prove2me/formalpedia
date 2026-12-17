-- Prove2me | Theorems.hex_b7.hex_44.Thm_P2M_GlobalTheory_T_exists_levelPoint_pow_eq__dcc8c23e7223
-- name    : P2M_GlobalTheory_T_exists_levelPoint_pow_eq__dcc8c23e7223
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:46:17.213179+00:00
-- url     : https://prove2.me/theorems/b744be14-a067-5b3b-b253-89d6a486b02d
-- title:
--   P2 M Global Theory T exists level Point pow eq  dcc8c23e7223: P2 M Global Theory T exists level Point pow eq  dcc8c23e7223
-- statement:
--   The P2 M Global Theory T exists level Point pow eq  dcc8c23e7223 construction uses the P2 M Global Theory T exists level Point pow eq  dcc8c23e7223 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelPointPowEqStatement.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelPointPowEqStatement.lean#L15-L16

import Mathlib
import Definitions.hex_42.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelPointPowEq
import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_90.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelPointPowEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_levelPoint_pow_eq__dcc8c23e7223 : ∀ (K : Type) [Field K] [IsAlgClosed K] (Q : PolAV (Sp K)) (m g : ℕ) (hg : Q.g = g) (ze : Γ(Sp K, ⊤)ˣ) (lev : Level Q (m ^ 2) ze) (z : baseOver (Sp K) ⟶ Q.A), 0 < m → z ^ m = 1 → ∃ a : Fin (2 * g) → ZMod (m ^ 2), GlobalTheory.levelPoint lev hg a ^ m = z := by sorry

alias «GlobalTheory».«T».«exists_levelPoint_pow_eq'» := P2M_GlobalTheory_T_exists_levelPoint_pow_eq__dcc8c23e7223
