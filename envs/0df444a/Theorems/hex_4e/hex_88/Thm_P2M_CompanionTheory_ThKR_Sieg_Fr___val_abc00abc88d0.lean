-- Prove2me | Theorems.hex_4e.hex_88.Thm_P2M_CompanionTheory_ThKR_Sieg_Fr___val_abc00abc88d0
-- name    : P2M_CompanionTheory_ThKR_Sieg_Fr___val_abc00abc88d0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T17:12:13.422453+00:00
-- url     : https://prove2.me/theorems/4e88585a-60ed-557e-bff3-da3037ee496f
-- title:
--   P2 M Companion Theory Th KR Sieg Fr   val abc00abc88d0: P2 M Companion Theory Th KR Sieg Fr   val abc00abc88d0
-- statement:
--   The P2 M Companion Theory Th KR Sieg Fr   val abc00abc88d0 construction uses the P2 M Companion Theory Th KR Sieg Fr   val abc00abc88d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/ThickeningEstimates/LieGroupReduction/SiegelMod.lean#L169-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/ThickeningEstimates/LieGroupReduction/SiegelMod.lean#L169-L170

import Definitions.hex_c9.hex_fb.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelHaar
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_3a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddEquivAddHaarCharEqOfIsOpenEmbeddingRestrictStatement
import Definitions.hex_32.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddEquivAddHaarCharProdCongrStatement
import Definitions.hex_d9.hex_e5.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory MeasureTheory.Measure Topology Set Matrix
open Formalism.UG (cT cT_mul cT_one)
open scoped NNReal ENNReal Pointwise
open CompanionTheory CompanionTheory.ThKR CompanionTheory.ThKR.Sieg
variable {R : Type} [CommRing R] {s : R →+* R} {n k : ℕ} {J : Matrix (Fin n) (Fin n) R} {X Y : Matrix (Fin n) (Fin k) R}
variable [Invertible (2 : R)]

theorem P2M_CompanionTheory_ThKR_Sieg_Fr___val_abc00abc88d0 (h : Fr s J X Y) (Z₀ Z : W1 s J X Y) :
    (h.β Z₀ Z).1 = (⅟2 : R) • (cT s Z.1 * J * Z₀.1 - cT s Z₀.1 * J * Z.1) := by sorry

alias «CompanionTheory».«ThKR».«Sieg».«Fr».«β_val» := P2M_CompanionTheory_ThKR_Sieg_Fr___val_abc00abc88d0
