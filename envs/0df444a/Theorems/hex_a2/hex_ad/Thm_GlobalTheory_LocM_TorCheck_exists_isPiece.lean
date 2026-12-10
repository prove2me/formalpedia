-- Prove2me | Theorems.hex_a2.hex_ad.Thm_GlobalTheory_LocM_TorCheck_exists_isPiece
-- name    : GlobalTheory.LocM.TorCheck.exists_isPiece
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T09:25:28.322385+00:00
-- url     : https://prove2.me/theorems/a2ad0468-a8c2-5245-96f3-6674ef059198
-- title:
--   Tor Check: exists is Piece
-- statement:
--   The Tor Check construction uses the exists is Piece property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EqZeroOfApplySelf.lean#L79-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EqZeroOfApplySelf.lean#L79-L113

import Mathlib
import Definitions.hex_97.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIvDOfDefinite
import Definitions.hex_dd.hex_46.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqZeroOfApplySelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.TorCheck
variable {O : Type} [CommRing O] {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E)

theorem GlobalTheory.LocM.TorCheck.exists_isPiece (M : ℕ) (hM : M ≠ 0) :
    0 < (InvFun.minVal (𝓞 E)).evalZ ((M : ℤ) • HostModel.trForm H) ∧
    (InvFun.minVal (𝓞 E)).LinearOn ![(M : ℤ) • HostModel.trForm H] ∧
    ∃ ℓ, IsPiece H (InvFun.minVal (𝓞 E)) 1 ![(M : ℤ) • HostModel.trForm H] ℓ := by sorry
