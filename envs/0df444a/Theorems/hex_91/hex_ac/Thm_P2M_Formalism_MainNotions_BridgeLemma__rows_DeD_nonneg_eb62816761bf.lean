-- Prove2me | Theorems.hex_91.hex_ac.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_DeD_nonneg_eb62816761bf
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_DeD_nonneg_eb62816761bf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:28:28.98523+00:00
-- url     : https://prove2.me/theorems/91ac736d-db3c-57ab-a807-9bd0bd151437
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows De D nonneg eb62816761bf: P2 M Formalism Main Notions Bridge Lemma  rows De D nonneg eb62816761bf
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows De D nonneg eb62816761bf construction uses the P2 M Formalism Main Notions Bridge Lemma  rows De D nonneg eb62816761bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDeg.lean#L175-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDeg.lean#L175-L183

import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
import Definitions.hex_03.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDeg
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
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
variable {C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm : ℝ} {q : ℕ}

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_DeD_nonneg_eb62816761bf (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q) (s : ℕ) {x y : GramM D}
    (gx : wordPairGramGood X u u' large₂ c x) (gy : wordPairGramGood X u u' large₂ c y) : 0 ≤ rows_DeD D u u' s x y := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_DeD_nonneg» := P2M_Formalism_MainNotions_BridgeLemma__rows_DeD_nonneg_eb62816761bf
