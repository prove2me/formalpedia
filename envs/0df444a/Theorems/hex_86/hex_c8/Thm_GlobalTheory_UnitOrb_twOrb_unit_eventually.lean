-- Prove2me | Theorems.hex_86.hex_c8.Thm_GlobalTheory_UnitOrb_twOrb_unit_eventually
-- name    : GlobalTheory.UnitOrb.twOrb_unit_eventually
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:19:43.228849+00:00
-- url     : https://prove2.me/theorems/86c8dab4-c430-55c3-a009-4b1feaa13d00
-- title:
--   Unit Orb: tw Orb unit eventually
-- statement:
--   The Unit Orb construction uses the tw Orb unit eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralSphericalUnit.lean#L24-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralSphericalUnit.lean#L24-L138

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_aa.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralPropertiesStatement
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Definitions.hex_d5.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyBezoutSeparableDerivativeAdicIntegersStatement
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMaxCompactGLOfCommuteEtaleCharpolyBoundedStatement
import Definitions.hex_45.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralConjEtaleMemCentralizerMulIntegralGLStatement
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertIntegralTwistedConjugatesTwistedCentralizerStatement
import Definitions.hex_fa.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSphericalUnit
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
open GlobalTheory GlobalTheory.UnitOrb

theorem GlobalTheory.UnitOrb.twOrb_unit_eventually : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (n : ℕ) (S : Set (Pl E)), IsSection S → ∀ P ∈ Ell E n, ∀ᶠ w in cofinite, ∀ y : GLw n w, (nrmL n w y).val.charpoly = atPl w P → twOrb (thL n w) (GlobalTheory.LFun.KGL w n) y ((GlobalTheory.LFun.KGL w n : Set (GLw n w)).indicator 1) = if ∃ g : GLw n w, g⁻¹ * y * thL n w g ∈ GlobalTheory.LFun.KGL w n then 1 else 0 := by sorry
