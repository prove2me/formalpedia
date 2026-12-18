-- Prove2me | Theorems.hex_90.hex_29.Thm_GlobalTheory_Mum_TensTor_zpow_sum_tens
-- name    : GlobalTheory.Mum.TensTor.zpow_sum_tens
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:59:09.28703+00:00
-- url     : https://prove2.me/theorems/90298f1f-671b-5dc7-a220-56f10c68ca3e
-- title:
--   Tens Tor: zpow sum tens
-- statement:
--   The Tens Tor construction uses the zpow sum tens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorDegenerationDataTorsionIsometryOnto.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorDegenerationDataTorsionIsometryOnto.lean#L24-L30

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_e7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensFacts
import Definitions.hex_60.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegenerationValuesAlgClosedFieldStatement
import Definitions.hex_85.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorTorsionPointOfComponentTupleStatement
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComponentTupleTensorTorsionUnimodularStatement
import Definitions.hex_63.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorTorsionAddComponentwiseStatement
import Definitions.hex_dc.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorTorsionPointEquivIffComponentsEquivStatement
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorTorsionTowerNsmulComponentwiseStatement
import Definitions.hex_63.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingTensorTorsionEqProdComponentsStatement
import Definitions.hex_5d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorQuotientTorsionOrderActionMatrixStatement
import Definitions.hex_ff.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDegenerationDataTorsionIsometryOnto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory.Ex GlobalTheory.Mum.TensTor
noncomputable section

theorem GlobalTheory.Mum.TensTor.zpow_sum_tens {M κ : Type} [CommGroup M] (a : M) (s : Finset κ) (f : κ → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by sorry
