-- Prove2me | Theorems.hex_a3.hex_bd.Thm_P2M_Formalism_MainNotions_S_Lem_Comparison__z_mem_orth_7ff631a87ccf
-- name    : P2M_Formalism_MainNotions_S_Lem_Comparison__z_mem_orth_7ff631a87ccf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:19:41.126246+00:00
-- url     : https://prove2.me/theorems/a3bd9930-ef7d-5ec7-8786-695e6a1f39bb
-- title:
--   P2 M Formalism Main Notions S Lem Comparison  z mem orth 7ff631a87ccf: P2 M Formalism Main Notions S Lem Comparison  z mem orth 7ff631a87ccf
-- statement:
--   The P2 M Formalism Main Notions S Lem Comparison  z mem orth 7ff631a87ccf construction uses the P2 M Formalism Main Notions S Lem Comparison  z mem orth 7ff631a87ccf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/AutLzFiniteOfLoop.lean#L19-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/AutLzFiniteOfLoop.lean#L19-L32

import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_60.hex_07.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lem Formalism.MainNotions.S.Lem.Comparison₂
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem P2M_Formalism_MainNotions_S_Lem_Comparison__z_mem_orth_7ff631a87ccf {T : E} (F : LFlag S r T) : F.fl.z ∈ orth S (Xsp F) := by sorry

alias «Formalism».«MainNotions».«S».«Lem».«Comparison₂».«z_mem_orth» := P2M_Formalism_MainNotions_S_Lem_Comparison__z_mem_orth_7ff631a87ccf
