-- Prove2me | Theorems.hex_81.hex_7a.Thm_GlobalTheory_Mem_WildChar_le_exp_neg_one_of_lt_one
-- name    : GlobalTheory.Mem.WildChar.le_exp_neg_one_of_lt_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T10:34:32.881392+00:00
-- url     : https://prove2.me/theorems/817adcc4-dc9e-4927-acb7-ffdabd985135
-- title:
--   Wild Char: le exp neg one of lt one
-- statement:
--   The Wild Char construction uses the le exp neg one of lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValuedPowSubOneLtOne.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValuedPowSubOneLtOne.lean#L12-L19

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongrOfAbsNormPrime
import Definitions.hex_46.hex_45.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsAbsoluteValueOfIsDiscreteValuationRing
import Definitions.hex_9c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationPowSubPowLe
import Definitions.hex_af.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedPowSubOneLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host IsLocalRing Polynomial
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.WildChar

theorem GlobalTheory.Mem.WildChar.le_exp_neg_one_of_lt_one {g : WithZero (Multiplicative ℤ)} (hy : g < 1) :
    g ≤ WithZero.exp (-1 : ℤ) := by sorry
