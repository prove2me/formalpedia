-- Prove2me | Theorems.hex_c9.hex_c2.Thm_GlobalTheory_FrobHecke_frobValue_isRoot_heckePoly
-- name    : GlobalTheory.FrobHecke.frobValue_isRoot_heckePoly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T17:04:25.767933+00:00
-- url     : https://prove2.me/theorems/c9c229a7-f42d-5fc0-b502-e8fc26f1dd36
-- title:
--   Frob Hecke: frob Value is Root hecke Poly
-- statement:
--   The Frob Hecke construction uses the frob Value is Root hecke Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/NewformTwistNorms/SatakeRootsLocalCorrespondence.lean#L54-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/NewformTwistNorms/SatakeRootsLocalCorrespondence.lean#L54-L101

import Mathlib
import Definitions.hex_58.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SemisimpleLevels_FlagPol
import Definitions.hex_d4.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SemisimpleLevels_SsCalcP
import Definitions.hex_c8.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_Imports
import Definitions.hex_25.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Hypotheses2
import Definitions.hex_80.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_CompatAtLQ
import Definitions.hex_2c.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_WDAbove
import Definitions.hex_f3.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_NewformAut
import Definitions.hex_f1.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_SatFrob
import Definitions.hex_82.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_LocCompR
import Definitions.hex_0c.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_SatLoc
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_30.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_NewformTwistNorms_WeilDeligneFrobeniusEigenvalueOfFullFlag
import Definitions.hex_12.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_NewformTwistNorms_OrdinaryFlagInertiaWeights
import Definitions.hex_15.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_NewformTwistNorms_ExistsCuspidalSatakeAtPrimeToLevelOfNewform
import Definitions.hex_ac.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_NewformTwistNorms_LocalMemPrincipalCongruence
import Definitions.hex_9e.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_NewformTwistNorms_SatakeRootsLocalCorrespondence
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.CuspRep GlobalTheory.LocLanglands GlobalTheory.LocGL Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.FrobHecke

theorem GlobalTheory.FrobHecke.frobValue_isRoot_heckePoly : Af.Hypotheses₂ → ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ι : Qbar l ≃+* ℂ) (e : ℕ) (V : R2 Ω l) (A : ValuationSubring Ω) (κ : Fin 2 → ↥(Dec (F := ℚ) A) →* (Qbar l)ˣ) (g : Newform (2 * e + 1)), l ≠ 2 → 1 ≤ e → Continuous V → IsIrr V → (∃ M : ℕ, 1 ≤ M ∧ LevelAway l M V) → (∃ M : ℕ, 1 ≤ M ∧ KillsMu M (dt V)) → OverL l A → IsFlagOn V (Dec (F := ℚ) A) κ → (∀ s : ↥(Dec (F := ℚ) A), (s : G ℚ Ω) ∈ Ine (F := ℚ) A → κ 0 s = cycBar ℚ Ω l s ^ (e : ℤ) ∧ κ 1 s = cycBar ℚ Ω l s ^ (-(e : ℤ))) → g.Att ι (tw V (cycBar ℚ Ω l ^ (-(e : ℤ)))) → ¬ l ∣ g.M → ∀ σ : ↥(Dec (F := ℚ) A), IsFrob A l (σ : G ℚ Ω) → ∃ α : ℂ, (g.heckePoly l).IsRoot α ∧ (α = ι ((κ 0 σ * cycBar ℚ Ω l σ ^ (-(e : ℤ)) : (Qbar l)ˣ) : Qbar l) ∨ α⁻¹ = ι ((κ 0 σ * cycBar ℚ Ω l σ ^ (-(e : ℤ)) : (Qbar l)ˣ) : Qbar l)) := by sorry
