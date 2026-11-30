-- Prove2me | Theorems.hex_c6.hex_eb.Thm_GlobalTheory_CoherentDense_eq_zero_of_inner_monomial
-- name    : GlobalTheory.CoherentDense.eq_zero_of_inner_monomial
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:02:11.935815+00:00
-- url     : https://prove2.me/theorems/c6eb0ae5-fbfb-51d1-a4fa-f066229d6714
-- title:
--   Coherent Dense: eq zero of inner monomial
-- statement:
--   The Coherent Dense construction uses the eq zero of inner monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DenseSpanCoherentVectorsFock.lean#L68-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DenseSpanCoherentVectorsFock.lean#L68-L76

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_87.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegBaseY
import Definitions.hex_8f.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseSpanCoherentVectorsFock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc GlobalTheory.OscGauss Matrix
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CoherentDense
open MvPolynomial

theorem GlobalTheory.CoherentDense.eq_zero_of_inner_monomial {σ : Type} [DecidableEq σ] (F : Fock σ) (u : F.H)
    (h : ∀ α, inner ℂ u (F.ι (monomial α 1)) = 0) : u = 0 := by sorry
