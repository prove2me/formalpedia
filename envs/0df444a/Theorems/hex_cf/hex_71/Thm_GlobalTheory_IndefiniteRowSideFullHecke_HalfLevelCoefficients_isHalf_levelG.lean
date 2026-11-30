-- Prove2me | Theorems.hex_cf.hex_71.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HalfLevelCoefficients_isHalf_levelG
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.HalfLevelCoefficients.isHalf_levelG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:39:22.381976+00:00
-- url     : https://prove2.me/theorems/cf716d5e-0c2d-5775-b7d9-5587ad27fd89
-- title:
--   Half Level Coefficients: is Half level G
-- statement:
--   The Half Level Coefficients construction uses the is Half level G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/HalfLevelCoefficients.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/HalfLevelCoefficients.lean#L18-L21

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.HalfLevelCoefficients.isHalf_levelG (D : D7) : IsHalf D (MbOf D [D.host.g 0, D.host.g 1]) := by sorry
