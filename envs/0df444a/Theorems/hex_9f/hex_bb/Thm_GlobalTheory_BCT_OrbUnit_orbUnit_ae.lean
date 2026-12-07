-- Prove2me | Theorems.hex_9f.hex_bb.Thm_GlobalTheory_BCT_OrbUnit_orbUnit_ae
-- name    : GlobalTheory.BCT.OrbUnit.orbUnit_ae
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:01:34.004476+00:00
-- url     : https://prove2.me/theorems/9fbb8501-a6ef-55bd-8b10-e62a067dd097
-- title:
--   Orb Unit: orb Unit ae
-- statement:
--   The Orb Unit construction uses the orb Unit ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalIntegralUnitIndicatorEventuallyOneClass.lean#L97-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalIntegralUnitIndicatorEventuallyOneClass.lean#L97-L115

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_7d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalConjugationInvolutiveValuationPreservingStatement
import Definitions.hex_d6.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralLiftCoprimeDerivativeStatement
import Definitions.hex_62.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralConjSetLocalUnitaryEqDoubleCosetStatement
import Definitions.hex_06.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactPartCentralizerLeConjIntegralUnitaryStatement
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSignFullCharpolyEqOneStatement
import Definitions.hex_6b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSignKernelCharFactorConjInvariantStatement
import Definitions.hex_cb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalSignEqOneOfIntegralSeparableReductioStatement
import Definitions.hex_ce.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralUnitIndicatorEventuallyOneClass
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.OrbUnit

theorem GlobalTheory.BCT.OrbUnit.orbUnit_ae : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ n : ℕ, 1 ≤ n → ∀ (S : Set (Pl E)), IsSection S → ∀ P ∈ Ell E n, ∀ᶠ w in cofinite, ∀ γ : UL n w, γ.1.val.charpoly = atPl w P → (twOrb (MonoidHom.id _) (KL n w) γ ((KL n w : Set (UL n w)).indicator 1) = if ∃ g : UL n w, g⁻¹ * γ * g ∈ KL n w then 1 else 0) ∧ kapSign n w (atPl w P) γ.1 = 1 ∧ ∀ Q₁ : (w.adicCompletion E)[X], Q₁ ∣ atPl w P → (∃ g : UL n w, g⁻¹ * γ * g ∈ KL n w) → kapSign n w Q₁ γ.1 = 1 := by sorry
