-- Prove2me | Theorems.hex_74.hex_b2.Thm_GlobalTheory_EtC_ConeRes_homotopy_of_mk_eq
-- name    : GlobalTheory.EtC.ConeRes.homotopy_of_mk_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:37:18.044611+00:00
-- url     : https://prove2.me/theorems/74b2c5bb-53b3-5cae-8ea3-9ec5de57fa78
-- title:
--   Cone Res: homotopy of mk eq
-- statement:
--   The Cone Res construction uses the homotopy of mk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShortExactMappingConeResolutionHomotopyEquiv.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShortExactMappingConeResolutionHomotopyEquiv.lean#L22-L29

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackBijectiveOfQuasiIso
import Definitions.hex_b6.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactMappingConeResolutionHomotopyEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ConeRes
variable {C : Type*} [Category C] [Abelian C]

theorem GlobalTheory.EtC.ConeRes.homotopy_of_mk_eq {K L : CochainComplex C ℤ} {f g : K ⟶ L}
    (h : CohomologyClass.mk (Cocycle.ofHom f) = CohomologyClass.mk (Cocycle.ofHom g)) : Nonempty (Homotopy f g) := by sorry
