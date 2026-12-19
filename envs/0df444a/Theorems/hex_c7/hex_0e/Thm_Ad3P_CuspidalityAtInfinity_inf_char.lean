-- Prove2me | Theorems.hex_c7.hex_0e.Thm_Ad3P_CuspidalityAtInfinity_inf_char
-- name    : Ad3P.CuspidalityAtInfinity.inf_char
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T01:38:51.336885+00:00
-- url     : https://prove2.me/theorems/c70e5b65-df34-585e-8276-4aa8e0f1d91c
-- title:
--   Cuspidality At Infinity: inf char
-- statement:
--   The Cuspidality At Infinity construction uses the inf char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/CyclicCharacterEigen/FinsumOfIntegral.lean#L514-L523
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/CyclicCharacterEigen/FinsumOfIntegral.lean#L514-L523

import Definitions.hex_67.hex_96.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_PropEG
import Definitions.hex_01.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_PCuspSSDB
import Definitions.hex_ca.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_CoeSmEqSymm
import Definitions.hex_8d.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_SphZero
import Definitions.hex_9e.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_SphDict
import Definitions.hex_b6.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_MemIffLocal
import Definitions.hex_a6.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_PsiLoc
import Definitions.hex_04.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_HolRep
import Definitions.hex_98.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_QdetMemAdjSub
import Definitions.hex_03.hex_4f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_FinsumOfIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial UpperTheory.V UpperTheory.V.Af Matrix
open Ad3P Ad3P.CuspidalityAtInfinity
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
variable {V : Submodule ℂ (Ad3.G3 → ℂ)} (hV : Ad3.WhA V)

theorem Ad3P.CuspidalityAtInfinity.inf_char (π₀ : TR.CuspSub ℚ 3) {φ ψ : TR.Sm ℚ 3} (hψ : ψ ∈ π₀.V) (h0 : ψ ≠ 0)
    (hz : ∀ z : Module.End ℂ (TR.Sm ℚ 3), (∀ V, TR.IsStable V → ∀ x ∈ V, z x ∈ V) → ∀ c : ℂ, z φ = c • φ → z ψ = c • ψ)
    (k : ℕ) (hcap : ∀ v u, TR.cap v u φ = ((u + (k - 1)) * u * (u - (k - 1))) • φ) (v : InfinitePlace ℚ) :
    π₀.HasInfChar v {(k : ℂ) - 1, 0, 1 - (k : ℂ)} := by sorry
