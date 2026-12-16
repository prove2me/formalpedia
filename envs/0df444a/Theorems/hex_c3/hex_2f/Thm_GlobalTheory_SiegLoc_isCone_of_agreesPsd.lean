-- Prove2me | Theorems.hex_c3.hex_2f.Thm_GlobalTheory_SiegLoc_isCone_of_agreesPsd
-- name    : GlobalTheory.SiegLoc.isCone_of_agreesPsd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:42:00.737943+00:00
-- url     : https://prove2.me/theorems/c32fc029-fdd6-552e-8054-e650d82edfd1
-- title:
--   Sieg Loc: is Cone of agrees Psd
-- statement:
--   The Sieg Loc construction uses the is Cone of agrees Psd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelFamilyRefinedFanPullback.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelFamilyRefinedFanPullback.lean#L13-L16

import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTamePolyhedralFan
import Definitions.hex_66.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InConeOfCoordinateSquaresStatement
import Definitions.hex_a8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyBoundaryDivisorStatement
import Definitions.hex_06.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyRefinedFanPullback
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc GlobalTheory
open GlobalTheory GlobalTheory.SiegLoc

theorem GlobalTheory.SiegLoc.isCone_of_agreesPsd (g : ℕ) (φ φs : InvFun ℤ) (X : Type) [AddCommGroup X] [Module.Finite ℤ X]
    [Module.Free ℤ X] (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X) (hX : Module.finrank ℤ X ≤ g)
    (hA : AgreesPsd g φs φ) (hc : IsCone id φ γ) : IsCone id φs γ := by sorry
