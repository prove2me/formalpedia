-- Prove2me | Theorems.hex_86.hex_d3.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_den_pos_b0eb28d396e9
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_den_pos_b0eb28d396e9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:17:06.917939+00:00
-- url     : https://prove2.me/theorems/86d34c1f-aaba-554a-82e5-882b9f04c8bb
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows den pos b0eb28d396e9: P2 M Formalism Main Notions Bridge Lemma  rows den pos b0eb28d396e9
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows den pos b0eb28d396e9 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows den pos b0eb28d396e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDeg.lean#L103-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDeg.lean#L103-L109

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_den_pos_b0eb28d396e9 (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q) {Z : GramM D}
    (hZ : wordPairGramGood X u u' large₂ c Z) :
    0 < wordPairGramNorm D u u' Z * rows_KZ D u u' Z ^ (2 * D.R.k) * (Tr D u)⁻¹ ^ (D.R.k * D.R.f) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_den_pos» := P2M_Formalism_MainNotions_BridgeLemma__rows_den_pos_b0eb28d396e9
