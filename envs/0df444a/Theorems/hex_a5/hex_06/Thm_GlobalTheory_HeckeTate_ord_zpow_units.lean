-- Prove2me | Theorems.hex_a5.hex_06.Thm_GlobalTheory_HeckeTate_ord_zpow_units
-- name    : GlobalTheory.HeckeTate.ord_zpow_units
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:45:37.60316+00:00
-- url     : https://prove2.me/theorems/a5062273-5998-56b6-8151-46ef07de0306
-- title:
--   Hecke Tate: ord zpow units
-- statement:
--   The Hecke Tate construction uses the ord zpow units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalArtinUnitOfUniformizer.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalArtinUnitOfUniformizer.lean#L12-L19

import Mathlib
import Definitions.hex_8e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharZeroAdicCompletion
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecompositionGroupLocalGaloisIso
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_d2.hex_25.Def_GroundTheory_LocalFields_ConductorReciprocity
import Definitions.hex_12.hex_69.Def_GroundTheory_LocalFields_LubinTateReciprocity
import Definitions.hex_69.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinUnitOfUniformizer
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.HeckeTate

theorem GlobalTheory.HeckeTate.ord_zpow_units {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (x : kˣ) (n : ℤ) : GlobalTheory.SmGL.ord k (x ^ n) = n * GlobalTheory.SmGL.ord k x := by sorry
