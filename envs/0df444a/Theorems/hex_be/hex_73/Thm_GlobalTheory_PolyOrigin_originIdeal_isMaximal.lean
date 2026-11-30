-- Prove2me | Theorems.hex_be.hex_73.Thm_GlobalTheory_PolyOrigin_originIdeal_isMaximal
-- name    : GlobalTheory.PolyOrigin.originIdeal_isMaximal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:46:03.674072+00:00
-- url     : https://prove2.me/theorems/be736e99-b344-5306-9d86-4c181ad58fc5
-- title:
--   Poly Origin: origin Ideal is Maximal
-- statement:
--   The Poly Origin construction uses the origin Ideal is Maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartBundleIntersectionSymmetry.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartBundleIntersectionSymmetry.lean#L16-L19

import Mathlib
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_e5.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalStageTensorPolynomialOrigin
import Definitions.hex_60.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartBundleIntersectionSymmetry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PolyOrigin

theorem GlobalTheory.PolyOrigin.originIdeal_isMaximal (T : Type) [CommRing T] [IsLocalRing T] :
    (GlobalTheory.KeyOriginCut.originIdeal T).IsMaximal := by sorry
