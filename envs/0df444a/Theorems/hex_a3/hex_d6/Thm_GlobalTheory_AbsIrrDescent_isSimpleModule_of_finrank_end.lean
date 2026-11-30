-- Prove2me | Theorems.hex_a3.hex_d6.Thm_GlobalTheory_AbsIrrDescent_isSimpleModule_of_finrank_end
-- name    : GlobalTheory.AbsIrrDescent.isSimpleModule_of_finrank_end
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:18:14.634823+00:00
-- url     : https://prove2.me/theorems/a3d6b7d3-9946-4162-bfb1-d81882ac8626
-- title:
--   Abs Irr Descent: is Simple Module of finrank end
-- statement:
--   The Abs Irr Descent construction uses the is Simple Module of finrank end property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSimpleModuleOfFinrankEnd.lean#L11-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSimpleModuleOfFinrankEnd.lean#L11-L40

import Mathlib
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_83.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsCharOfIsPrimitiveRoot
import Definitions.hex_19.hex_32.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsCharacterOverSubfieldOfRepresentation
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSimpleModuleOfFinrankEnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.AbsIrrDescent

theorem GlobalTheory.AbsIrrDescent.isSimpleModule_of_finrank_end {k R M : Type} [Field k] [Ring R] [Algebra k R] [AddCommGroup M] [Module R M]
    [Module k M] [IsScalarTower k R M] [SMulCommClass R k M] [IsSemisimpleModule R M]
    (h : Module.finrank k (Module.End R M) = 1) : IsSimpleModule R M := by sorry
