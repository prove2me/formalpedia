-- Prove2me | Theorems.hex_7a.hex_fc.Thm_LateralTheory_EtaleFoundations_TwMulPf_transp_isTensor
-- name    : LateralTheory.EtaleFoundations.TwMulPf.transp_isTensor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:51:08.75113+00:00
-- url     : https://prove2.me/theorems/7afc10d0-26e1-518f-81d2-0b5a21ffda9a
-- title:
--   Tw Mul Pf: transp is Tensor
-- statement:
--   The Tw Mul Pf construction uses the transp is Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistTensorIsoOfGeneratorMapIso.lean#L52-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistTensorIsoOfGeneratorMapIso.lean#L52-L63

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

theorem LateralTheory.EtaleFoundations.TwMulPf.transp_isTensor {I J K K' : Cx R} (μ : Pair I J K) (ψ : K ≅ K') (hμ : μ.IsTensor) :
    (transp μ ψ).IsTensor := by sorry
