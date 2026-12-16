-- Prove2me | Theorems.hex_61.hex_e1.Thm_GlobalTheory_LKTorus_finite_doubleCoset
-- name    : GlobalTheory.LKTorus.finite_doubleCoset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-11T05:32:53.47399+00:00
-- url     : https://prove2.me/theorems/61e1613c-b35f-502f-ac60-ff8f9620e205
-- title:
--   LKTorus: finite double Coset
-- statement:
--   The LKTorus construction uses the finite double Coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDoubleCosetOfInvolutive.lean#L188-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDoubleCosetOfInvolutive.lean#L188-L199

import Mathlib
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdFMapAlgebraMap
import Definitions.hex_6c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongruenceUnitsBasisOfNbhdsStatement
import Definitions.hex_83.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnitsFiniteCosetsStatement
import Definitions.hex_f3.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesFiniteClassDecompositionStatement
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFiniteIdeleFactorizationStatement
import Definitions.hex_af.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalIdeleIntegralIffUnitStatement
import Definitions.hex_09.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedUnitsFinitelyManyNormsStatement
import Definitions.hex_b8.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleCosetOfInvolutive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
open GlobalTheory GlobalTheory.LKTorus

theorem GlobalTheory.LKTorus.finite_doubleCoset (L : Type) [Field L] [NumberField L] (c : L →ₐ[ℚ] L)
    (hc : ∀ (τ : L →+* ℂ) (x : L), τ (c x) = (starRingEnd ℂ) (τ x)) :
    letI : Algebra (FiniteAdeleRing (𝓞 ℚ) ℚ) (AfE ℚ L) := Algebra.TensorProduct.rightAlgebra
    letI : TopologicalSpace (AfE ℚ L) := moduleTopology (FiniteAdeleRing (𝓞 ℚ) ℚ) (AfE ℚ L)
    ∀ U : Subgroup (simTA L c), IsOpen (U : Set (simTA L c)) →
      Finite (DoubleCoset.Quotient (ratT L c : Set (simTA L c)) (U : Set (simTA L c))) := by sorry
