-- Prove2me | Theorems.hex_8b.hex_ab.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_stHH_mono_462ff76efdce
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_stHH_mono_462ff76efdce
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:10:19.765132+00:00
-- url     : https://prove2.me/theorems/8bab6f83-1123-5678-ace0-9a891033801c
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows st HH mono 462ff76efdce: P2 M Formalism Main Notions Bridge Lemma  rows st HH mono 462ff76efdce
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows st HH mono 462ff76efdce construction uses the P2 M Formalism Main Notions Bridge Lemma  rows st HH mono 462ff76efdce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsNDF.lean#L90-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsNDF.lean#L90-L96

import Definitions.hex_f9.hex_ac.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDn
import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_stHH_mono_462ff76efdce {C' Cl Cg cb Cu cT CT C0 A c' c : ℝ} (h1 : c' ≤ c) (h2 : 2 ≤ c + c')
    (h : UnitaryVolumeMass.stHH D large₂ u u' C' Cl Cg cb Cu cT CT C0 A c') : UnitaryVolumeMass.stHH D large₂ u u' C' Cl Cg cb Cu cT CT C0 A c := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_stHH_mono» := P2M_Formalism_MainNotions_BridgeLemma__rows_stHH_mono_462ff76efdce
