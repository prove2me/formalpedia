-- Prove2me | Theorems.hex_66.hex_59.Thm_PIW_NormChiNBi_sum_step
-- name    : PIW.NormChiNBi.sum_step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:21:51.479685+00:00
-- url     : https://prove2.me/theorems/66591517-16bb-5317-b9e3-7df2ac5fae86
-- title:
--   Norm Chi NBi: sum step
-- statement:
--   The Norm Chi NBi construction uses the sum step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L244-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L244-L250

import Definitions.hex_d6.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNCut
import Definitions.hex_de.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterNormMatrixInverse_FmatMulInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open PIW PIW.NormChiNBi
variable (I : AutInst)

theorem PIW.NormChiNBi.sum_step (g : ℕ) {ι : Type} [Fintype ι] (A B : ι → I.E ⊗[I.F] Af I.F)
    (h : ∀ a, ∃ t ∈ IntAf I.F I.E, A a = B a + (g : I.E ⊗[I.F] Af I.F) * t) :
    ∃ t ∈ IntAf I.F I.E, ∑ a, A a = ∑ a, B a + (g : I.E ⊗[I.F] Af I.F) * t := by sorry
