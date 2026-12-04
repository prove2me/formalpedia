-- Prove2me | Theorems.hex_c8.hex_cc.Thm_GlobalTheory_RSNonvan_norm_prod_sat_eq_one
-- name    : GlobalTheory.RSNonvan.norm_prod_sat_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:26.985666+00:00
-- url     : https://prove2.me/theorems/c8cc77b0-1a61-5ec5-a4fb-435b2b7fb8a9
-- title:
--   RSNonvan: norm prod sat eq one
-- statement:
--   The RSNonvan construction uses the norm prod sat eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormProdSatakeParametersUnitaryEqOne.lean#L11-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormProdSatakeParametersUnitaryEqOne.lean#L11-L62

import Mathlib
import Definitions.hex_4c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGoodEmptyIff
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_18.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormProdSatakeParametersUnitaryEqOne
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.JSW Filter Topology Formalism.UG GlobalTheory.RSNonvan
open GlobalTheory GlobalTheory.RSNonvan

theorem GlobalTheory.RSNonvan.norm_prod_sat_eq_one : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (σ : CG E a)
    (w : HeightOneSpectrum (𝓞 E)) (B : Multiset ℂˣ), σ.IsUnitary → σ.HasSat w B → ‖((B.prod : ℂˣ) : ℂ)‖ = 1 := by sorry
