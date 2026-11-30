-- Prove2me | Theorems.hex_9b.hex_3b.Thm_P2M_Formalism_MainNotions_BridgeLemma__partner_count_bound_mono_constant_fe69e3747178
-- name    : P2M_Formalism_MainNotions_BridgeLemma__partner_count_bound_mono_constant_fe69e3747178
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:26:02.450327+00:00
-- url     : https://prove2.me/theorems/9b3b389d-ff31-53fd-8ee1-41eb7a60796c
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  partner count bound mono constant fe69e3747178: P2 M Formalism Main Notions Bridge Lemma  partner count bound mono constant fe69e3747178
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  partner count bound mono constant fe69e3747178 construction uses the P2 M Formalism Main Notions Bridge Lemma  partner count bound mono constant fe69e3747178 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneF.lean#L72-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneF.lean#L72-L91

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

theorem P2M_Formalism_MainNotions_BridgeLemma__partner_count_bound_mono_constant_fe69e3747178 {C' Cl Cg cb Cu cT CT C0 A c' c : ℝ} (h1 : |c'| + 2 ≤ c)
    (h : UnitaryVolumeMass.PartnerCountBound D large₂ u u' C' Cl Cg cb Cu cT CT C0 A c') : UnitaryVolumeMass.PartnerCountBound D large₂ u u' C' Cl Cg cb Cu cT CT C0 A c := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«partner_count_bound_mono_constant» := P2M_Formalism_MainNotions_BridgeLemma__partner_count_bound_mono_constant_fe69e3747178
