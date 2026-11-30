-- Prove2me | Theorems.hex_ac.hex_39.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_RowBound_mono_91755fb69dbe
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_RowBound_mono_91755fb69dbe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:02:19.306136+00:00
-- url     : https://prove2.me/theorems/ac39b3f2-9ba9-5c1b-a792-aa031ff987f1
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows Row Bound mono 91755fb69dbe: P2 M Formalism Main Notions Bridge Lemma  rows Row Bound mono 91755fb69dbe
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows Row Bound mono 91755fb69dbe construction uses the P2 M Formalism Main Notions Bridge Lemma  rows Row Bound mono 91755fb69dbe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsNDn.lean#L153-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsNDn.lean#L153-L155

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_RowBound_mono_91755fb69dbe {Q : D.s.Pair u u' → Prop} {B B' : ℝ} (h : RowBound X Y Q B) (hB : B ≤ B')
    (hdim : 0 ≤ dimPi (hc := D.hcW) u) : RowBound X Y Q B' := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_RowBound_mono» := P2M_Formalism_MainNotions_BridgeLemma__rows_RowBound_mono_91755fb69dbe
