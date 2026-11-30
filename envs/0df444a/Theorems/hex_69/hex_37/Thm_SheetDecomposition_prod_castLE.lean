-- Prove2me | Theorems.hex_69.hex_37.Thm_SheetDecomposition_prod_castLE
-- name    : SheetDecomposition.prod_castLE
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:18:11.485973+00:00
-- url     : https://prove2.me/theorems/69370176-eb1f-5198-a534-9a02e19064ae
-- title:
--   Sheet Decomposition: prod cast LE
-- statement:
--   The Sheet Decomposition construction uses the prod cast LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushFibLinkA.lean#L159-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushFibLinkA.lean#L159-L164

import Definitions.hex_d3.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDefs
import Definitions.hex_e4.hex_8c.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFibLinkA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open GlobalTheory.CompanionTheory.Ar
variable {Ω₃ : Type} [Field Ω₃] (O : ValuationSubring Ω₃)

theorem SheetDecomposition.prod_castLE {M : Type} [CommMonoid M] {r : ℕ} (m : Fin r) (f : Fin r → M) :
    ∏ a : Fin (m + 1), f (Fin.castLE m.2 a) = ∏ m' ∈ Finset.Iic m, f m' := by sorry
