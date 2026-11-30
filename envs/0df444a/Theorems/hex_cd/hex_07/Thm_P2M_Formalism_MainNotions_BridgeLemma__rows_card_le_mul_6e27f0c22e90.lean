-- Prove2me | Theorems.hex_cd.hex_07.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_card_le_mul_6e27f0c22e90
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_card_le_mul_6e27f0c22e90
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:59:55.042032+00:00
-- url     : https://prove2.me/theorems/cd07642a-2b4d-517a-af4e-8c018cbb91c6
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows card le mul 6e27f0c22e90: P2 M Formalism Main Notions Bridge Lemma  rows card le mul 6e27f0c22e90
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows card le mul 6e27f0c22e90 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows card le mul 6e27f0c22e90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsCnt.lean#L194-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsCnt.lean#L194-L225

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_c2.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsCnt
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
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_card_le_mul_6e27f0c22e90 {α ι : Type} (Xs : Set α) (R : α → α → Prop) (hR : ∀ a ∈ Xs, R a a) (S : Finset ι) (f : ι → α)
    (hf : ∀ i ∈ S, f i ∈ Xs) (P : ℝ≥0∞)
    (hfib : ∀ i₀ ∈ S, ∀ S' : Finset ι, S' ⊆ S → (∀ i ∈ S', R (f i₀) (f i)) → ((S'.card : ℕ) : ℝ≥0∞) ≤ P) :
    ((S.card : ℕ) : ℝ≥0∞) ≤ ((cntCl Xs R : ℕ∞) : ℝ≥0∞) * P := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_card_le_mul» := P2M_Formalism_MainNotions_BridgeLemma__rows_card_le_mul_6e27f0c22e90
