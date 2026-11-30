-- Prove2me | Theorems.hex_c0.hex_ce.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_sum_prod_le_5240ad7f63cb
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_sum_prod_le_5240ad7f63cb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:01:13.734365+00:00
-- url     : https://prove2.me/theorems/c0ce9aa4-0c37-53ca-a890-116f1c986fcc
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows sum prod le 5240ad7f63cb: P2 M Formalism Main Notions Bridge Lemma  rows sum prod le 5240ad7f63cb
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows sum prod le 5240ad7f63cb construction uses the P2 M Formalism Main Notions Bridge Lemma  rows sum prod le 5240ad7f63cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsSiz.lean#L34-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsSiz.lean#L34-L58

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_sum_prod_le_5240ad7f63cb {α ι κ : Type} [Fintype ι] [Fintype κ] (Λ : ι → AddSubgroup (κ → ℂ))
    (hΛ : ∀ i, ∀ x ∈ Λ i, x ≠ 0 → 1 ≤ ∏ v, ‖x v‖) (S : Finset α) (x : α → ι → κ → ℂ)
    (hx : ∀ Z ∈ S, ∀ i, x Z i ∈ Λ i) (hinj : ∀ Z ∈ S, ∀ Z' ∈ S, x Z = x Z' → Z = Z') :
    ∑ Z ∈ S, ∏ i, sumOfSquaredModuli (x Z i) ≤ ((41 : ℝ) ^ Fintype.card κ) ^ Fintype.card ι := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_sum_prod_le» := P2M_Formalism_MainNotions_BridgeLemma__rows_sum_prod_le_5240ad7f63cb
