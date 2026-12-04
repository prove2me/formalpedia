-- Prove2me | Theorems.hex_85.hex_40.Thm_PIW_NormChiNBi_hA_mL_right
-- name    : PIW.NormChiNBi.hA_mL_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:04:58.092781+00:00
-- url     : https://prove2.me/theorems/85405547-f953-54a9-932c-cfd1b6b11383
-- title:
--   Norm Chi NBi: h A m L right
-- statement:
--   The Norm Chi NBi construction uses the h A m L right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L157-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L157-L173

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

theorem PIW.NormChiNBi.hA_mL_right (m : ℕ) {δ w : VA I} (hδ : δ ∈ mL I m) (hw : w ∈ I.Lf) :
    ∃ t ∈ IntAf I.F I.E, hA I w δ = (m : I.E ⊗[I.F] Af I.F) * t := by sorry
