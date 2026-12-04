-- Prove2me | Theorems.hex_4c.hex_64.Thm_P2M_PIW_NormChiNBi_hA_fmat__57d7c9f61b45
-- name    : P2M_PIW_NormChiNBi_hA_fmat__57d7c9f61b45
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:22:23.6577+00:00
-- url     : https://prove2.me/theorems/4c64c7ae-accb-50e1-8617-28d7dc31e379
-- title:
--   P2 M PIW Norm Chi NBi h A fmat  57d7c9f61b45: P2 M PIW Norm Chi NBi h A fmat  57d7c9f61b45
-- statement:
--   The P2 M PIW Norm Chi NBi h A fmat  57d7c9f61b45 construction uses the P2 M PIW Norm Chi NBi h A fmat  57d7c9f61b45 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L41-L43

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

theorem P2M_PIW_NormChiNBi_hA_fmat__57d7c9f61b45 (k : I.Gf) (x y : VA I) : hA I (I.fmat k *ᵥ x) (I.fmat k *ᵥ y) = hA I x y := by sorry

alias «PIW».«NormChiNBi».«hA_fmat'» := P2M_PIW_NormChiNBi_hA_fmat__57d7c9f61b45
