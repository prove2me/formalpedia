-- Prove2me | Theorems.hex_a1.hex_44.Thm_Formalism_MainNotions_BridgeLemma_data_T_ne_g
-- name    : Formalism.MainNotions.BridgeLemma.data_T_ne_g
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:00:04.660559+00:00
-- url     : https://prove2.me/theorems/a1442b70-f079-5a2b-9750-fdd2ef5f201e
-- title:
--   Bridge Lemma: data T ne g
-- statement:
--   The Bridge Lemma construction uses the data T ne g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/IdentityCellAdmissibleOfLift.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/IdentityCellAdmissibleOfLift.lean#L16-L21

import Definitions.hex_18.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_UnitriangularFrameLift
import Definitions.hex_52.hex_b0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdScal
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdUnit
import Definitions.hex_0f.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdRoot
import Definitions.hex_88.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfLift
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.MainNotions.BridgeLemma.data_T_ne_g {C0 : ℝ} (h : StandingNumericalData D C0) (u : D.what₂.Word) :
    (D.mem u).A.T ≠ D.host.g 0 ∧ (D.mem u).A.T ≠ D.host.g 1 := by sorry
