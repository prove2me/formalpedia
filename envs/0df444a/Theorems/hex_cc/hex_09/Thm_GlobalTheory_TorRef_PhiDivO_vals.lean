-- Prove2me | Theorems.hex_cc.hex_09.Thm_GlobalTheory_TorRef_PhiDivO_vals
-- name    : GlobalTheory.TorRef.PhiDivO.vals
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:35:52.270698+00:00
-- url     : https://prove2.me/theorems/cc09846f-a513-5985-801c-379be1d0aaf4
-- title:
--   Phi Div O: vals
-- statement:
--   The Phi Div O construction uses the vals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PhiDivisorOrderHolds.lean#L50-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PhiDivisorOrderHolds.lean#L50-L62

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_cc.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormsOnConesStatement
import Definitions.hex_3d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralLinearFormOnBasisStatement
import Definitions.hex_d3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormRealCombinationStatement
import Definitions.hex_56.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FreeAndRankBoundIntegersStatement
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorOrderHolds
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_87.hex_ac.Thm_GlobalTheory_PreTorusInvariance_vals
import Theorems.hex_2e.hex_73.Thm_GlobalTheory_PreUnifLocal_IsQuotIso_vals
import Theorems.hex_5a.hex_90.Thm_GlobalTheory_PreUnif_IsPullMap_vals
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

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
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.PhiDivO
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.TorRef.PhiDivO.vals {H : Host E} {q g : ℕ} {φs : InvFun ℤ} {𝒩 : Finset ℕ} {φ : InvFun (𝓞 E)}
    (hg : Module.finrank ℚ E * q ≤ g) (hs : IsPolFan id g φs) (hR : Refines H q φs 𝒩 φ)
    {X : Type} [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X]
    (hX : Module.finrank (𝓞 E) X ≤ q) {m : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X} (hγ : IsCone H.bar φ γ) (i : Fin m) :
    (∃ n : ℕ, φ.evalZ (γ i) = n) ∧ ∃ n : ℕ, (resInt (𝓞 E) φs).evalZ (γ i) = n := by sorry
