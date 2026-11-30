-- Prove2me | Theorems.hex_7e.hex_f4.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_Kt_KZ_627464fba74c
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_Kt_KZ_627464fba74c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:17:02.536582+00:00
-- url     : https://prove2.me/theorems/7ef41b50-ecc5-5185-a6bb-4e85b905ced9
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows Kt KZ 627464fba74c: P2 M Formalism Main Notions Bridge Lemma  rows Kt KZ 627464fba74c
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows Kt KZ 627464fba74c construction uses the P2 M Formalism Main Notions Bridge Lemma  rows Kt KZ 627464fba74c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDeg.lean#L27-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDeg.lean#L27-L37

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_Kt_KZ_627464fba74c (hrd : 0 < D.host.rdE) (t : D.s.Term u u') : rows_Kt Y t = rows_KZ D u u' (termGramMatrix X t) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_Kt_KZ» := P2M_Formalism_MainNotions_BridgeLemma__rows_Kt_KZ_627464fba74c
