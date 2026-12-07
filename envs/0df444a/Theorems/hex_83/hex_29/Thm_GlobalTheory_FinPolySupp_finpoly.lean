-- Prove2me | Theorems.hex_83.hex_29.Thm_GlobalTheory_FinPolySupp_finpoly
-- name    : GlobalTheory.FinPolySupp.finpoly
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:15:02.332174+00:00
-- url     : https://prove2.me/theorems/8329edf4-fb37-5392-9661-49a8b2333e0d
-- title:
--   Fin Poly Supp: finpoly
-- statement:
--   The Fin Poly Supp construction uses the finpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/UnitaryBaseChangeCharacters/UnitaryBaseChangeLinks/FiniteEllipticCharpolysSupport.lean#L107-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/UnitaryBaseChangeCharacters/UnitaryBaseChangeLinks/FiniteEllipticCharpolysSupport.lean#L107-L142

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_00.hex_9c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_55.hex_79.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_EllipticCharpolySelfReciprocal
import Definitions.hex_2b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMonicUnitRootsBoundedDenominatorNumberFielStatement
import Definitions.hex_36.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIntegerDenominatorOfValuationBoundsStatement
import Definitions.hex_98.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyCoeffDetInvValuationBoundedOfIsCompactGLStatement
import Definitions.hex_53.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemSectionConjStatement
import Definitions.hex_9f.hex_9d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_FiniteEllipticCharpolysSupport
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.FinPolySupp
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.FinPolySupp.finpoly : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (n : ℕ) (S : Set (Pl E)), IsSection S → ∀ f : ∀ w : Pl E, UL n w → ℂ, (∀ w, HasCompactSupport (f w)) → (∀ᶠ w in (cofinite : Filter (Pl E)), f w = (KL n w : Set (UL n w)).indicator 1) → {P : E[X] | P ∈ Ell E n ∧ ∀ w ∈ S, ∃ y : UL n w, f w y ≠ 0 ∧ y.1.val.charpoly = atPl w P}.Finite := by sorry
