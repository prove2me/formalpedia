-- Prove2me | Theorems.hex_bc.hex_9a.Thm_GlobalTheory_EtC_HCofan_comm_el
-- name    : GlobalTheory.EtC.HCofan.comm_el
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:37:43.828648+00:00
-- url     : https://prove2.me/theorems/bc9abe5c-b49b-5cf7-95fb-090e8990b3db
-- title:
--   HCofan: comm el
-- statement:
--   The HCofan construction uses the comm el property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceCohomologyLevelwiseCoproductBijective.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceCohomologyLevelwiseCoproductBijective.lean#L9-L12

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_7b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyComplexOfSheafCocycleClassProperties
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HCXBijectiveStatement
import Definitions.hex_06.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCohomologyLevelwiseCoproductBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.HCofan

theorem GlobalTheory.EtC.HCofan.comm_el {C D : AbCx} (φ : C ⟶ D) (i j : ℤ) (x : C.X i) : φ.f j (C.d i j x) = D.d i j (φ.f i x) := by sorry
