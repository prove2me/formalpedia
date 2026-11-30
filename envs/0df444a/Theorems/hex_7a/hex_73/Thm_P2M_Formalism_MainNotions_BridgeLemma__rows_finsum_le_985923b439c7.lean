-- Prove2me | Theorems.hex_7a.hex_73.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_finsum_le_985923b439c7
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_finsum_le_985923b439c7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:01:13.594425+00:00
-- url     : https://prove2.me/theorems/7a73e183-e0ca-56fe-a8da-11d38c623a35
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows finsum le 985923b439c7: P2 M Formalism Main Notions Bridge Lemma  rows finsum le 985923b439c7
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows finsum le 985923b439c7 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows finsum le 985923b439c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsSiz.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsSiz.lean#L20-L32

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_70.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsSiz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_finsum_le_985923b439c7 {κ : Type} [Fintype κ] (Λ : AddSubgroup (κ → ℂ))
    (hΛ : ∀ x ∈ Λ, x ≠ 0 → 1 ≤ ∏ v, ‖x v‖) (T : Finset (κ → ℂ)) (hT : ∀ y ∈ T, y ∈ Λ) :
    ∑ y ∈ T, sumOfSquaredModuli y ≤ (41 : ℝ) ^ Fintype.card κ := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_finsum_le» := P2M_Formalism_MainNotions_BridgeLemma__rows_finsum_le_985923b439c7
