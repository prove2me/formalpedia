-- Prove2me | Theorems.hex_88.hex_16.Thm_Formalism_MainNotions_BridgeLemma_scal_e_notMem
-- name    : Formalism.MainNotions.BridgeLemma.scal_e_notMem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:32:16.601929+00:00
-- url     : https://prove2.me/theorems/8816f2c0-1b85-55c8-9765-2512909ef0d2
-- title:
--   Bridge Lemma: scal e not Mem
-- statement:
--   The Bridge Lemma construction uses the scal e not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/IdScal.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/IdScal.lean#L40-L47

import Definitions.hex_18.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_UnitriangularFrameLift
import Definitions.hex_52.hex_b0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdScal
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
open Formalism.MainNotions.S Formalism.BasicNotions Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}

theorem Formalism.MainNotions.BridgeLemma.scal_e_notMem (F : FlagG S r T) (a : Fin r) : F.e a ∉ F.Xa a.val := by sorry
