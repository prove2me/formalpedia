-- Prove2me | Theorems.hex_93.hex_51.Thm_P2M_GlobalTheory_InvFieldComm_one_left__801c5db1960d
-- name    : P2M_GlobalTheory_InvFieldComm_one_left__801c5db1960d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-11T05:54:40.458569+00:00
-- url     : https://prove2.me/theorems/93514a6d-7e6a-5dd0-8fda-9a5e8925aebc
-- title:
--   P2 M Global Theory Inv Field Comm one left  801c5db1960d: P2 M Global Theory Inv Field Comm one left  801c5db1960d
-- statement:
--   The P2 M Global Theory Inv Field Comm one left  801c5db1960d construction uses the P2 M Global Theory Inv Field Comm one left  801c5db1960d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantVectorFieldsCommuteOfCommGroupScheme.lean#L145-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantVectorFieldsCommuteOfCommGroupScheme.lean#L145-L147

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_ad.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantVectorFieldsCommuteOfCommGroupScheme
import Theorems.hex_6d.hex_55.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Chart_one_left__f4b8b6e904c4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.Heat GlobalTheory.FormalOrigin
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InvFieldComm
variable {R : Type} [CommRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G]

theorem P2M_GlobalTheory_InvFieldComm_one_left__801c5db1960d {T : Over (Sp R)} : (1 : T ⟶ G).left = T.hom ≫ η[G].left := by sorry

alias «GlobalTheory».«InvFieldComm».«one_left'» := P2M_GlobalTheory_InvFieldComm_one_left__801c5db1960d
