-- Prove2me | Theorems.hex_d1.hex_f2.Thm_P2M_Formalism_MainNotions_S_Lem_Comparison__one_mem_NLam_2aa879443ad4
-- name    : P2M_Formalism_MainNotions_S_Lem_Comparison__one_mem_NLam_2aa879443ad4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T06:14:09.031425+00:00
-- url     : https://prove2.me/theorems/d1f2b164-b2f9-4387-b3bc-bfcc794ffc08
-- title:
--   P2 M Formalism Main Notions S Lem Comparison  one mem NLam 2aa879443ad4: P2 M Formalism Main Notions S Lem Comparison  one mem NLam 2aa879443ad4
-- statement:
--   The P2 M Formalism Main Notions S Lem Comparison  one mem NLam 2aa879443ad4 construction uses the P2 M Formalism Main Notions S Lem Comparison  one mem NLam 2aa879443ad4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/AutLzFiniteOfLoop.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/AutLzFiniteOfLoop.lean#L50-L56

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

theorem P2M_Formalism_MainNotions_S_Lem_Comparison__one_mem_NLam_2aa879443ad4 {D : D7} (Λ : Submodule (𝓞 D.host.E) (VS D).V) {T : D.host.E} (F : LFlag (VS D) D.R.rS T) :
    (1 : (VS D).V ≃ₗ[D.host.E] (VS D).V) ∈ NLam Λ F := by sorry

alias «Formalism».«MainNotions».«S».«Lem».«Comparison₂».«one_mem_NLam» := P2M_Formalism_MainNotions_S_Lem_Comparison__one_mem_NLam_2aa879443ad4
