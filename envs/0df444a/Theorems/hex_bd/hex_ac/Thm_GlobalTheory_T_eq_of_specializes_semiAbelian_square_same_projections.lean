-- Prove2me | Theorems.hex_bd.hex_ac.Thm_GlobalTheory_T_eq_of_specializes_semiAbelian_square_same_projections
-- name    : GlobalTheory.T.eq_of_specializes_semiAbelian_square_same_projections
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:53:56.658335+00:00
-- url     : https://prove2.me/theorems/bdac7b55-3bb8-5e72-bfe3-2fffd8a39f00
-- title:
--   T: eq of specializes semi Abelian square same projections
-- statement:
--   The T construction uses the eq of specializes semi Abelian square same projections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfSpecializesSemiAbelianSquareSameProjectionsStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfSpecializesSemiAbelianSquareSameProjectionsStatement.lean#L12-L13

import Mathlib
import Definitions.hex_bb.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSpecializesSemiAbelianSquareSameProjections
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_d4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSpecializesSemiAbelianSquareSameProjectionsStatement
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

theorem GlobalTheory.T.eq_of_specializes_semiAbelian_square_same_projections : ∀ (R : Type) [CommRing R] [IsLocalRing R] (G : Over (Sp R)) [GrpObj G], IsSemiAbelian G → ∀ x : G.left, G.hom x = closedPoint R → IsClosed ({x} : Set G.left) → ∀ p q : (G ⊗ G).left, (fst G G).left p = x → (fst G G).left q = x → (snd G G).left p = (snd G G).left q → p ⤳ q → p = q := by sorry
