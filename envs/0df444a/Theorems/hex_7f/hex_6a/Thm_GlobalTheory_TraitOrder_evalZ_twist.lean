-- Prove2me | Theorems.hex_7f.hex_6a.Thm_GlobalTheory_TraitOrder_evalZ_twist
-- name    : GlobalTheory.TraitOrder.evalZ_twist
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T10:07:54.366704+00:00
-- url     : https://prove2.me/theorems/7f6a1362-aa72-55bf-8c63-8b70d15bc59c
-- title:
--   Trait Order: eval Z twist
-- statement:
--   The Trait Order construction uses the eval Z twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolarizationTransferModels.lean#L85-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolarizationTransferModels.lean#L85-L102

import Mathlib
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_cb.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialSupportHolds
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStableOfNoBoundary
import Definitions.hex_95.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SemiAbelianModelDeterminedByGenericFibre
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.FiniteStable
open GlobalTheory GlobalTheory.TraitOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.TraitOrder.evalZ_twist {φ : InvFun (𝓞 E)} (hφ : IsTwInv H φ) (σ : 𝓞 E ≃+* 𝓞 E) (hσ : σ H.w0 = H.w0) {X : Type}
    [AddCommGroup X] [m : Module (𝓞 E) X] [hf : Module.Finite (𝓞 E) X]
    (hf' : @Module.Finite (𝓞 E) X _ _ (Module.compHom _ σ.toRingHom)) (be : LinearMap.BilinForm ℤ X) :
    @InvFun.evalZ _ _ φ X _ (Module.compHom _ σ.toRingHom) hf' be = φ.evalZ be := by sorry
