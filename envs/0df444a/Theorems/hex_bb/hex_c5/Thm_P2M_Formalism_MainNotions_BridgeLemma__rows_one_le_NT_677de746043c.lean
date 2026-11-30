-- Prove2me | Theorems.hex_bb.hex_c5.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_NT_677de746043c
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_NT_677de746043c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:27:14.359401+00:00
-- url     : https://prove2.me/theorems/bbc5546e-f3dd-5284-a3da-a3795eacaa03
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows one le NT 677de746043c: P2 M Formalism Main Notions Bridge Lemma  rows one le NT 677de746043c
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows one le NT 677de746043c construction uses the P2 M Formalism Main Notions Bridge Lemma  rows one le NT 677de746043c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsNDn.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsNDn.lean#L81-L83

import Definitions.hex_07.hex_1f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsND
import Definitions.hex_f9.hex_ac.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDn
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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_NT_677de746043c (D : D7) (w : D.what₂.Word) : 1 ≤ NT D w := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_one_le_NT» := P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_NT_677de746043c
