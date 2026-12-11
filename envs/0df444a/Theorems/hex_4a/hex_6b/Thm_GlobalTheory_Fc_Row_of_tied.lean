-- Prove2me | Theorems.hex_4a.hex_6b.Thm_GlobalTheory_Fc_Row_of_tied
-- name    : GlobalTheory.Fc.Row.of_tied
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T15:29:17.058368+00:00
-- url     : https://prove2.me/theorems/4a6bb8fc-1770-55b7-81cb-b8fd22e71628
-- title:
--   Row: of tied
-- statement:
--   The Row construction uses the of tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MapBaseTiedSel.lean#L118-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MapBaseTiedSel.lean#L118-L129

import Mathlib
import Definitions.hex_95.hex_54.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ColumnCompatibleSelection
import Definitions.hex_55.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseRankDimension
import Definitions.hex_1c.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RowSideOfCompatibleThetaPair
import Definitions.hex_d1.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_NonzeroIndexPlaceIndepConstants
import Definitions.hex_ff.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapBaseTiedSel
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.EX GlobalTheory.EX.OB
open GlobalTheory GlobalTheory.Fc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem GlobalTheory.Mem.Top
variable {Q Q' : V4.Slot} {Lk : LkT Bundle}

theorem GlobalTheory.Fc.Row.of_tied {Lk' : LkT TiedBundle} (hQ : ∀ K X f T c, Q K X f T c → Q' K X f T c)
    (hL : EvP fun _ K => ∀ β : BPt K, β.Is Q → ∀ (c : ℝ) (b : Bundle β.D β.O c), Lk K β c b → ∃ t : b.Comparison₂, Lk' K β c ⟨b, t⟩)
    {H : ∀ 𝒜 : FamClass, RawSel TiedBundle 𝒜 → Prop} (h : Row Q' Lk' H) :
    Row Q Lk fun 𝒜 σ => ∃ τ : TieSel σ, H 𝒜 (compatibleSelection σ τ) := by sorry
