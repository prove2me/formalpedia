-- Prove2me | Theorems.hex_69.hex_a6.Thm_GlobalTheory_CongW_TypeExists_exists_congruence_surj
-- name    : GlobalTheory.CongW.TypeExists.exists_congruence_surj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:47:43.832116+00:00
-- url     : https://prove2.me/theorems/69a6371c-fbc5-56ac-bbae-ff146982e677
-- title:
--   Type Exists: exists congruence surj
-- statement:
--   The Type Exists construction uses the exists congruence surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionFreeSurjZmod.lean#L75-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionFreeSurjZmod.lean#L75-L166

import Mathlib
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIntegralOpW
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_c2.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMatrixNoInvariantSubspaceFiniteFieldStatement
import Definitions.hex_04.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAddHomZmodPrimePowOneOfNotIsUnitStatement
import Definitions.hex_20.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCongruenceKernelTraceCharacterStatement
import Definitions.hex_f3.hex_33.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalCongruencePrimePowTorsionFreeStatement
import Definitions.hex_78.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralUnitPairingOfIrreducibleReductionAStatement
import Definitions.hex_b1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JacquetModuleCoinvariantsSubsingletonOfCharConjStatement
import Definitions.hex_28.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnipotentRadicalFlagStabilizerStatement
import Definitions.hex_c9.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdicCompletionCongruenceSubgroupsOpenCompactSmalStatement
import Definitions.hex_34.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalComponentEigenvectorSplitPlaceStatement
import Definitions.hex_09.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionFreeSurjZmod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongW Formalism.UG
open Matrix
open GlobalTheory GlobalTheory.CongW GlobalTheory.CongW.TypeExists
variable {R : Type} [CommRing R]
open GlobalTheory.CongW.TypeExists

theorem GlobalTheory.CongW.TypeExists.exists_congruence_surj : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {l : ℕ} [Fact l.Prime] {a : ℕ}, 1 ≤ a → ∀ (w₀ : HeightOneSpectrum (𝓞 E)), ((l : ℕ) : 𝓞 E) ∈ w₀.asIdeal → ∀ (m : ℕ) (N : Set (GL (Fin a) (w₀.adicCompletion E))), IsOpen N → (1 : GL (Fin a) (w₀.adicCompletion E)) ∈ N → ∃ (J : Subgroup (GL (Fin a) (w₀.adicCompletion E))) (θ : J →* Multiplicative (ZMod (l ^ m))), (J : Set (GL (Fin a) (w₀.adicCompletion E))) ⊆ N ∧ IsOpen (J : Set (GL (Fin a) (w₀.adicCompletion E))) ∧ IsCompact (J : Set (GL (Fin a) (w₀.adicCompletion E))) ∧ (∀ x ∈ J, ∀ k : ℕ, 0 < k → x ^ k = 1 → x = 1) ∧ Function.Surjective θ := by sorry
