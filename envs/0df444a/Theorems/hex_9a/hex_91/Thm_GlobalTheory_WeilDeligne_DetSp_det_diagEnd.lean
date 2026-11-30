-- Prove2me | Theorems.hex_9a.hex_91.Thm_GlobalTheory_WeilDeligne_DetSp_det_diagEnd
-- name    : GlobalTheory.WeilDeligne.DetSp.det_diagEnd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:48:43.802328+00:00
-- url     : https://prove2.me/theorems/9a91faec-1752-5d47-8cb4-d7fbdc13fce1
-- title:
--   Det Sp: det diag End
-- statement:
--   The Det Sp construction uses the det diag End property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LpCharacterEigenProduct.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LpCharacterEigenProduct.lean#L24-L29

import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_b0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LpCharacterEigenProduct
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.DetSp
open Polynomial TensorProduct Module

theorem GlobalTheory.WeilDeligne.DetSp.det_diagEnd {m : ℕ} (c : Fin m → ℂ) : LinearMap.det (diagEnd c) = ∏ i, c i := by sorry
