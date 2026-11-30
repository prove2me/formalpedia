-- Prove2me | Theorems.hex_65.hex_0e.Thm_LateralTheory_EtaleFoundations_TwMulPf_sgl_map_f_zero
-- name    : LateralTheory.EtaleFoundations.TwMulPf.sgl_map_f_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:50:38.682018+00:00
-- url     : https://prove2.me/theorems/650efbd8-56ce-5061-ac3b-c54849f645e1
-- title:
--   Tw Mul Pf: sgl map f zero
-- statement:
--   The Tw Mul Pf construction uses the sgl map f zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistTensorIsoOfGeneratorMapIso.lean#L65-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistTensorIsoOfGeneratorMapIso.lean#L65-L69

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_6a.hex_dd.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistSingletonTensorGenMul
import Definitions.hex_9d.hex_9b.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistTensorIsoOfGeneratorMapIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwMulPf
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.TwMulPf.sgl_map_f_zero {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} (x : Sec F U) :
    Sec.map (((CochainComplex.singleFunctor (Shv R) 0).map φ).f 0) (Sec.map (sglι F) x) =
      Sec.map (sglι G) (Sec.map φ x) := by sorry
