-- Prove2me | Theorems.hex_79.hex_6b.Thm_GlobalTheory_T_tateTwistOneToRootsOfUnity_sections_surjective
-- name    : GlobalTheory.T.tateTwistOneToRootsOfUnity_sections_surjective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T14:11:57.393682+00:00
-- url     : https://prove2.me/theorems/796b5f9d-bf73-5dd5-b604-b1a30c1e3c0b
-- title:
--   T: tate Twist One To Roots Of Unity sections surjective
-- statement:
--   The T construction uses the tate Twist One To Roots Of Unity sections surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistOneToRootsOfUnitySectionsSurjectiveStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistOneToRootsOfUnitySectionsSurjectiveStatement.lean#L9-L10

import Mathlib
import Definitions.hex_97.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistOneToRootsOfUnitySectionsSurjective
import Mathlib
import Definitions.hex_54.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuValInjective
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_9f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistOneToRootsOfUnitySectionsSurjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GlobalTheory.EtC.MuTw
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tateTwistOneToRootsOfUnity_sections_surjective : ∀ (q : ℕ) [NeZero q] (U : Scheme.{0}), IsUnit (q : Γ(U, ⊤)) → Function.Surjective ((etaS q).hom.app (op U)).hom := by sorry
