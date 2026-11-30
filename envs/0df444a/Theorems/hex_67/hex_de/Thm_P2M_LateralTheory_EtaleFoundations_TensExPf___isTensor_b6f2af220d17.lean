-- Prove2me | Theorems.hex_67.hex_de.Thm_P2M_LateralTheory_EtaleFoundations_TensExPf___isTensor_b6f2af220d17
-- name    : P2M_LateralTheory_EtaleFoundations_TensExPf___isTensor_b6f2af220d17
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:30:52.444074+00:00
-- url     : https://prove2.me/theorems/67de2b87-677a-4607-8a21-facc6327f134
-- title:
--   P2 M Lateral Theory Etale Foundations Tens Ex Pf   is Tensor b6f2af220d17: P2 M Lateral Theory Etale Foundations Tens Ex Pf   is Tensor b6f2af220d17
-- statement:
--   The P2 M Lateral Theory Etale Foundations Tens Ex Pf   is Tensor b6f2af220d17 construction uses the P2 M Lateral Theory Etale Foundations Tens Ex Pf   is Tensor b6f2af220d17 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistMultiplicationTensorExistsOfComple.lean#L74-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistMultiplicationTensorExistsOfComple.lean#L74-L91

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_9d.hex_9b.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistTensorIsoOfGeneratorMapIso
import Definitions.hex_04.hex_18.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistMultiplicationTensorExistsOfComple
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
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TensExPf
open LateralTheory.EtaleFoundations.TwMulPf
open scoped TensorProduct DirectSum
variable {R : Type} [CommRing R]

theorem P2M_LateralTheory_EtaleFoundations_TensExPf___isTensor_b6f2af220d17 {A B : Shv R} {K : Cx R} (τ : Pair (sgl A) (sgl B) K) (hτ : τ.IsTensor) :
    (μ τ).IsTensor := by sorry

alias «LateralTheory».«EtaleFoundations».«TensExPf».«μ_isTensor» := P2M_LateralTheory_EtaleFoundations_TensExPf___isTensor_b6f2af220d17
