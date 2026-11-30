-- Prove2me | Theorems.hex_7c.hex_75.Thm_P2M_RH_P2M_GlobalTheory_PolyRealU_coord_star__3c45849f52ce_995bdad7ffe88850
-- name    : P2M_RH_P2M_GlobalTheory_PolyRealU_coord_star__3c45849f52ce_995bdad7ffe88850
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:39:13.344292+00:00
-- url     : https://prove2.me/theorems/7c755e8b-0b16-5e74-a13a-8c3e4d226395
-- title:
--   P2 M RH P2 M Global Theory Poly Real U coord star  3c45849f52ce 995bdad7ffe88850: P2 M RH P2 M Global Theory Poly Real U coord star  3c45849f52ce 995bdad7ffe88850
-- statement:
--   The P2 M RH P2 M Global Theory Poly Real U coord star  3c45849f52ce 995bdad7ffe88850 construction uses the P2 M RH P2 M Global Theory Poly Real U coord star  3c45849f52ce 995bdad7ffe88850 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryCoordinateAlgebraDense.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryCoordinateAlgebraDense.lean#L27-L29

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_00.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitsAlgebraMap
import Definitions.hex_10.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousOfMem
import Definitions.hex_36.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryCoordinateAlgebraDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.PolyRealU
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
omit [NumberField E] [IsCMField E]

theorem P2M_RH_P2M_GlobalTheory_PolyRealU_coord_star__3c45849f52ce_995bdad7ffe88850 (τ : E →+* ℂ) (z : Cinf E) : coord τ (star z) = star (coord τ z) := by sorry

alias «GlobalTheory».«PolyRealU».«coord_star'» := P2M_RH_P2M_GlobalTheory_PolyRealU_coord_star__3c45849f52ce_995bdad7ffe88850
