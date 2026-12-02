-- Prove2me | Theorems.hex_85.hex_25.Thm_GlobalTheory_T_exists_strictlyHenselianEtaleStalk_over_point
-- name    : GlobalTheory.T.exists_strictlyHenselianEtaleStalk_over_point
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:42:45.588322+00:00
-- url     : https://prove2.me/theorems/85250365-ed5f-5627-975b-514303a9918a
-- title:
--   T: exists strictly Henselian Etale Stalk over point
-- statement:
--   The T construction uses the exists strictly Henselian Etale Stalk over point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStrictlyHenselianEtaleStalkOverPointStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStrictlyHenselianEtaleStalkOverPointStatement.lean#L7-L8

import Mathlib
import Definitions.hex_52.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStrictlyHenselianEtaleStalkOverPoint
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_b5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStrictlyHenselianEtaleStalkOverPointStatement
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_strictlyHenselianEtaleStalk_over_point : ∀ (S : Scheme.{0}) (U : Over S), Etale U.hom → ∀ u : U.left, ∃ (O : Type) (_ : CommRing O) (s : Spec (CommRingCat.of O) ⟶ S) (g : Over.mk s ⟶ U), IsStalk O s ∧ ∃ v, g.left v = u := by sorry
