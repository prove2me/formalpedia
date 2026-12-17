-- Prove2me | Theorems.hex_92.hex_f6.Thm_GlobalTheory_PolPull_isPol_pull
-- name    : GlobalTheory.PolPull.isPol_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:15:44.657906+00:00
-- url     : https://prove2.me/theorems/92f6f36e-75c5-5830-adb0-b183d98c88cc
-- title:
--   Pol Pull: is Pol pull
-- statement:
--   The Pol Pull construction uses the is Pol pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPolPull.lean#L16-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPolPull.lean#L16-L59

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_5c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferWithFunction
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
import Definitions.hex_f4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartOfTwistedMapStatement
import Definitions.hex_b2.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolPull
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.PolPull

theorem GlobalTheory.PolPull.isPol_pull : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l l' : Level H) (Xo : Moduli D l)
    (Xo' : Moduli D l') (c : Coeff l) (c' : Coeff l') (Z : GMod Xo c) (Z' : GMod Xo' c') (BD : EffCartierData Z.X)
    (BD' : EffCartierData Z'.X) (f : InvFun (𝓞 E)) (m : ℕ) (b : 𝓞 c.F →+* 𝓞 c'.F) (σ : 𝓞 E ≃+* 𝓞 E)
    (r : Xo'.XF c' ⟶ Xo.XF c) (ν : TwMap σ Z'.oF.t Z.oF.t r) (π : Z'.X ⟶ Z.X) (hπ : π ≫ Z.s = Z'.s ≫ spMap b)
    (mu : TwMap σ Z'.t Z.t π), IsTwInv H f → σ H.w0 = H.w0 → IsFinite (pullback.lift π Z'.s hπ) →
    Z'.j ≫ π = r ≫ Z.j → IsPol f m Z BD → IsPhiDiv f Z' BD' → IsPol f m Z' BD' := by sorry
