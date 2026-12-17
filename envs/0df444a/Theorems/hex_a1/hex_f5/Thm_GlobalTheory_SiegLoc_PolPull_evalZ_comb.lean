-- Prove2me | Theorems.hex_a1.hex_f5.Thm_GlobalTheory_SiegLoc_PolPull_evalZ_comb
-- name    : GlobalTheory.SiegLoc.PolPull.evalZ_comb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:17:44.300278+00:00
-- url     : https://prove2.me/theorems/a1f51b5a-70e8-53a3-a8bd-736a45405d87
-- title:
--   Pol Pull: eval Z comb
-- statement:
--   The Pol Pull construction uses the eval Z comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelFamilyPolarizationAmple.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelFamilyPolarizationAmple.lean#L14-L20

import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_57.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyNormalCompactifyStatement
import Definitions.hex_a8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyProperExtensionStatement
import Definitions.hex_bc.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilySemiabelianExtendsStatement
import Definitions.hex_9a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyPolarizationAmple
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_88.hex_1e.Thm_Formalism_L2_FormalSeriesBounds_Cart_Good_comb
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_4e.hex_c0.Thm_P2M_GlobalTheory_ShFam_Descent_Comparison__comb_d2b71234ad24
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc GlobalTheory
noncomputable section
open GlobalTheory GlobalTheory.SiegLoc GlobalTheory.SiegLoc.PolPull

theorem GlobalTheory.SiegLoc.PolPull.evalZ_comb {O : Type} [CommRing O] {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X] (a : ℕ)
    (ψ : InvFun O) (b : ℕ) (φ : InvFun O) (β : LinearMap.BilinForm ℤ X) :
    (comb a ψ b φ).evalZ β = a * ψ.evalZ β + b * φ.evalZ β := by sorry
