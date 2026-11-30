-- Prove2me | Theorems.hex_da.hex_2d.Thm_GlobalTheory_DetSat_mem_valuationSubring_of_indep
-- name    : GlobalTheory.DetSat.mem_valuationSubring_of_indep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:59:53.610921+00:00
-- url     : https://prove2.me/theorems/da2d3285-2fcb-4835-89d8-c08bc2c5643d
-- title:
--   Det Sat: mem valuation Subring of indep
-- statement:
--   The Det Sat construction uses the mem valuation Subring of indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/MemNabStdOfDetMulIntegral.lean#L11-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/MemNabStdOfDetMulIntegral.lean#L11-L49

import Mathlib
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_3a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MemNabStdOfDetMulIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.FrameRead
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.DetSat

theorem GlobalTheory.DetSat.mem_valuationSubring_of_indep {K σ ι : Type} [Field K] [Fintype ι] (A : ValuationSubring K)
    (q : ι → MvPolynomial σ ℤ)
    (hq : LinearIndependent (IsLocalRing.ResidueField A)
      (fun i => map (Int.castRingHom (IsLocalRing.ResidueField A)) (q i)))
    (c : ι → K) (hc : ∀ m, (∑ i, c i • map (Int.castRingHom K) (q i)).coeff m ∈ A) (i : ι) : c i ∈ A := by sorry
