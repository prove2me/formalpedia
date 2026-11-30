-- Prove2me | Theorems.hex_8b.hex_46.Thm_P2M_Formalism_MainNotions_BridgeLemma__switch_bound_mono_constant_4ee7bcf2bcd8
-- name    : P2M_Formalism_MainNotions_BridgeLemma__switch_bound_mono_constant_4ee7bcf2bcd8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:25:58.269615+00:00
-- url     : https://prove2.me/theorems/8b46d25a-1336-5ad1-af49-d527b45252be
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  switch bound mono constant 4ee7bcf2bcd8: P2 M Formalism Main Notions Bridge Lemma  switch bound mono constant 4ee7bcf2bcd8
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  switch bound mono constant 4ee7bcf2bcd8 construction uses the P2 M Formalism Main Notions Bridge Lemma  switch bound mono constant 4ee7bcf2bcd8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneF.lean#L59-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneF.lean#L59-L70

import Definitions.hex_ce.hex_be.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneE
import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
import Definitions.hex_ae.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneF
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
variable {D : D7} {large₂ : SizeData₂ D} {u u' : D.what₂.Word}

theorem P2M_Formalism_MainNotions_BridgeLemma__switch_bound_mono_constant_4ee7bcf2bcd8 {C' Cl Cg cb Cu cT CT C0 A c' c : ℝ} (h1 : |c'| + 2 ≤ c)
    (h : UnitaryVolumeMass.stSW D large₂ u u' C' Cl Cg cb Cu cT CT C0 A c') : UnitaryVolumeMass.stSW D large₂ u u' C' Cl Cg cb Cu cT CT C0 A c := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«switch_bound_mono_constant» := P2M_Formalism_MainNotions_BridgeLemma__switch_bound_mono_constant_4ee7bcf2bcd8
