-- Prove2me | Theorems.hex_bb.hex_70.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HalfLevelCoefficients_isParAt_parAt
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.HalfLevelCoefficients.isParAt_parAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:39:26.958857+00:00
-- url     : https://prove2.me/theorems/bb70ed4a-3b02-50ba-b5db-840796b941a9
-- title:
--   Half Level Coefficients: is Par At par At
-- statement:
--   The Half Level Coefficients construction uses the is Par At par At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/HalfLevelCoefficients.lean#L118-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/HalfLevelCoefficients.lean#L118-L120

import Mathlib
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_97.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatumOfRecordSignature
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_5f.hex_3f.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HalfLevelCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HalfLevelCoefficients
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem GlobalTheory.IndefiniteRowSideFullHecke.HalfLevelCoefficients.isParAt_parAt (D : D7) (hF : OFull D) (hz : OZeta D) (hN : N1ab) (Mb : Ideal (𝓞 D.host.E))
    (h : IsHalf D Mb) : IsParAt D Mb (parAt D hF hz hN Mb h) := by sorry
