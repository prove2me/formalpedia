-- Prove2me | Theorems.hex_b1.hex_d7.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_Dmin_ne_iff_ec5bcb46a696
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_Dmin_ne_iff_ec5bcb46a696
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:38:44.269957+00:00
-- url     : https://prove2.me/theorems/b1d72883-a503-47fe-aa50-6ac3000216ea
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows Dmin ne iff ec5bcb46a696: P2 M Formalism Main Notions Bridge Lemma  rows Dmin ne iff ec5bcb46a696
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows Dmin ne iff ec5bcb46a696 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows Dmin ne iff ec5bcb46a696 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTie.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTie.lean#L56-L62

import Definitions.hex_18.hex_e8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsAll
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Definitions.hex_17.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTie
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_Dmin_ne_iff_ec5bcb46a696 (hrd : 0 < D.host.rdE) (t : D.s.Term u u') (τ : D.what₂.Tau) (l : ℕ) (hl : l ≤ D.R.rS + 1) :
    DminN (Y.W τ).z (Y.W τ).z' (Y.γ t τ) l ≠ 0 ↔ leadMinorE (termGramMatrix X t) l ≠ 0 := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_Dmin_ne_iff» := P2M_Formalism_MainNotions_BridgeLemma__rows_Dmin_ne_iff_ec5bcb46a696
