-- Prove2me | Theorems.hex_50.hex_59.Thm_PIW_NormChiNBi_sigA_int
-- name    : PIW.NormChiNBi.sigA_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:04:26.833335+00:00
-- url     : https://prove2.me/theorems/5059ced2-3a5f-5fd2-8e98-f9dc2b11a8b2
-- title:
--   Norm Chi NBi: sig A int
-- statement:
--   The Norm Chi NBi construction uses the sig A int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L81-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L81-L94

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

theorem PIW.NormChiNBi.sigA_int {c : I.E ⊗[I.F] Af I.F} (hc : c ∈ IntAf I.F I.E) : sigA I c ∈ IntAf I.F I.E := by sorry
