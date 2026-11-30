-- Prove2me | Theorems.hex_5a.hex_2d.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_thmA_318cf8a404ee
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_thmA_318cf8a404ee
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:56:17.987358+00:00
-- url     : https://prove2.me/theorems/5a2df2b6-6c17-5352-950c-14edff60b0a6
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows thm A 318cf8a404ee: P2 M Formalism Main Notions Bridge Lemma  rows thm A 318cf8a404ee
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows thm A 318cf8a404ee construction uses the P2 M Formalism Main Notions Bridge Lemma  rows thm A 318cf8a404ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsND.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsND.lean#L17-L26

import Definitions.hex_f4.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsLab
import Definitions.hex_07.hex_1f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsND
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
include Y

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_thmA_318cf8a404ee (hThA : VanishingOnXAndXPlus.adm14 D u u') (hSt : Cnt.Stand D u u') (p : D.s.Pair u u')
    (hG1 : D.s.Gterm (D.s.pfst p) ≠ 0) (hG2 : D.s.Gterm (D.s.psnd p) ≠ 0) (hs : 2 ≤ D.s.s0 p) :
    UnitaryVolumeMass.ThmA D (X.abelian₂ (D.s.pfst p)) (Tu D u) (Tu D u') (gS D) (X.fl (D.s.pfst p)) (X.fl' (D.s.pfst p))
      (X.fl' (D.s.psnd p)) (X.beta p) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_thmA» := P2M_Formalism_MainNotions_BridgeLemma__rows_thmA_318cf8a404ee
