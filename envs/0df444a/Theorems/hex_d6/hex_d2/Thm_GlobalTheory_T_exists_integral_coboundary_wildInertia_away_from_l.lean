-- Prove2me | Theorems.hex_d6.hex_d2.Thm_GlobalTheory_T_exists_integral_coboundary_wildInertia_away_from_l
-- name    : GlobalTheory.T.exists_integral_coboundary_wildInertia_away_from_l
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T12:37:49.738461+00:00
-- url     : https://prove2.me/theorems/d6d231ba-76df-5c02-bd0f-c7548fd5d5d2
-- title:
--   T: exists integral coboundary wild Inertia away from l
-- statement:
--   The T construction uses the exists integral coboundary wild Inertia away from l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralCoboundaryWildInertiaAwayFromLStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralCoboundaryWildInertiaAwayFromLStatement.lean#L9-L10

import Mathlib
import Definitions.hex_91.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralCoboundaryWildInertiaAwayFromL
import Mathlib
import Definitions.hex_c3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemCoc
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_c2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralCoboundaryWildInertiaAwayFromLStatement
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.KA GlobalTheory.InertCoh
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_integral_coboundary_wildInertia_away_from_l : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (W : R2 Ω l) (c : Coef l) (B : ValuationSubring Ω) (q : Pl), Continuous W → (∀ s i j, mat W s i j ∈ c.O) → IsPlaceOver B q → ((l : ℕ) : 𝓞 ℚ) ∉ q.asIdeal → ∀ z ∈ coc W c (Ine (F := ℚ) B), ∃ v : Fin 2 → Qbar l, (∀ i, v i ∈ c.O) ∧ ∀ σ : G ℚ Ω, (∀ y : Ω, y ≠ 0 → B.valuation (σ y / y - 1) < 1) → z σ = mat W σ *ᵥ v - v := by sorry
