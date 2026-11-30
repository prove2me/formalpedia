-- Prove2me | Theorems.hex_7e.hex_db.Thm_LateralTheory_EtaleFoundations_TensEx_tau_isTensor
-- name    : LateralTheory.EtaleFoundations.TensEx.tau_isTensor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:30:43.999127+00:00
-- url     : https://prove2.me/theorems/7edbf0ad-9205-5ad9-a127-042ba3ce2b00
-- title:
--   Tens Ex: tau is Tensor
-- statement:
--   The Tens Ex construction uses the tau is Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TPaTensExPf.lean#L144-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TPaTensExPf.lean#L144-L158

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_42.hex_c5.Def_Development_EtaleCohomology_TateTwists_TPairAssocPf
import Definitions.hex_68.hex_78.Def_Development_EtaleCohomology_TateTwists_TPaTensExPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TensEx
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.TensEx.tau_isTensor (I J : Cx R) : (tau I J).IsTensor := by sorry
