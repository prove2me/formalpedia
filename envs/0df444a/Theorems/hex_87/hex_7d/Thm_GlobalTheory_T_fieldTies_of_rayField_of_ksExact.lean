-- Prove2me | Theorems.hex_87.hex_7d.Thm_GlobalTheory_T_fieldTies_of_rayField_of_ksExact
-- name    : GlobalTheory.T.fieldTies_of_rayField_of_ksExact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:46:07.597646+00:00
-- url     : https://prove2.me/theorems/877dddbd-d9b4-5ec5-820d-0d77157fcc0b
-- title:
--   T: field Ties of ray Field of ks Exact
-- statement:
--   The T construction uses the field Ties of ray Field of ks Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IndexBoundCoefficientFieldOfExactSmallFieldStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IndexBoundCoefficientFieldOfExactSmallFieldStatement.lean#L9-L10

import Mathlib
import Definitions.hex_20.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndexBoundCoefficientFieldOfExactSmallField
import Definitions.hex_d3.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldTies
import Definitions.hex_f0.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroPlacesOverPrimes
import Definitions.hex_a9.hex_20.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LargeFor
import Definitions.hex_92.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndexBoundCoefficientFieldOfExactSmallFieldStatement
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Theta GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.AtMember
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fieldTies_of_rayField_of_ksExact : GlobalTheory.NT.RayField → ∀ (X : Stages) (f : Fr X.B.toPre) (δ : Fld.FieldDat X.B.toPre), X.B.KsExact δ f → FieldTies X.toD7 (Fr.at X f) := by sorry
