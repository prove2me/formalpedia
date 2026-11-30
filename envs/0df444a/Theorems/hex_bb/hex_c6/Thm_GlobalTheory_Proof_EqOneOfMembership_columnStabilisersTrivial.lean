-- Prove2me | Theorems.hex_bb.hex_c6.Thm_GlobalTheory_Proof_EqOneOfMembership_columnStabilisersTrivial
-- name    : GlobalTheory.Proof.EqOneOfMembership.columnStabilisersTrivial
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:19:15.119129+00:00
-- url     : https://prove2.me/theorems/bbc6bce0-4354-5df3-a84d-3433674b2cea
-- title:
--   Eq One Of Membership: column Stabilisers Trivial
-- statement:
--   The Eq One Of Membership construction uses the column Stabilisers Trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EqOneOfMembership.lean#L237-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EqOneOfMembership.lean#L237-L247

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_ce.hex_3f.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_TrivialColumnStabiliser
import Definitions.hex_21.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOneOfMembership
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.EqOneOfMembership
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.MainNotions.StandardLattice GlobalTheory.IndefiniteRowSideFullHecke.TrivialColumnStabiliser
open scoped TensorProduct

theorem GlobalTheory.Proof.EqOneOfMembership.columnStabilisersTrivial : ColumnStabilisersTrivial := by sorry
