-- Prove2me | Theorems.hex_ad.hex_94.Thm_GlobalTheory_QuotRational_map_twist_of_mem
-- name    : GlobalTheory.QuotRational.map_twist_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:57:08.584485+00:00
-- url     : https://prove2.me/theorems/ad94255a-7375-5fb0-8f2a-b7ac408e4616
-- title:
--   Quot Rational: map twist of mem
-- statement:
--   The Quot Rational construction uses the map twist of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapConjTransposeTwist.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapConjTransposeTwist.lean#L64-L68

import Mathlib
import Definitions.hex_58.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePartBase
import Definitions.hex_67.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapConjTransposeTwist
import Theorems.hex_ca.hex_e4.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_map_twist_of_mem
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.DivisionValues Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder
open GlobalTheory GlobalTheory.QuotRational
variable {K : Type} [Field K] [StarRing K]

theorem GlobalTheory.QuotRational.map_twist_of_mem (σ : K →+* ℂ) {n d : ℕ} (H : Matrix (Fin n) (Fin d) K) (hH : ∀ i j, H i j ∈ cmMax K) :
    H.map (twist σ) = H.map σ := by sorry
