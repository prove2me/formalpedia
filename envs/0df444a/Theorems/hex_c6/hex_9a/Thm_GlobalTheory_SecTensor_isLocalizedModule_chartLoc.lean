-- Prove2me | Theorems.hex_c6.hex_9a.Thm_GlobalTheory_SecTensor_isLocalizedModule_chartLoc
-- name    : GlobalTheory.SecTensor.isLocalizedModule_chartLoc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:40:59.736201+00:00
-- url     : https://prove2.me/theorems/c69aac11-97d1-59cf-8ab0-970da526d545
-- title:
--   Sec Tensor: is Localized Module chart Loc
-- statement:
--   The Sec Tensor construction uses the is Localized Module chart Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyTensorLineBundleGlobalSectionsEquiv.lean#L118-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyTensorLineBundleGlobalSectionsEquiv.lean#L118-L132

import Mathlib
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_63.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyTensorLineBundleGlobalSectionsEquiv
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
noncomputable section
open GlobalTheory GlobalTheory.SecTensor
open TensorProduct GlobalTheory.LB
variable {T : Scheme.{0}}

theorem GlobalTheory.SecTensor.isLocalizedModule_chartLoc [IsAffine T] (L : LB T) (hL : L.IsLB) (r : Γ(T, ⊤)) (i : L.ι)
    (h : T.basicOpen r ≤ L.U i) : IsLocalizedModule.Away r (chartLoc L r i h) := by sorry
