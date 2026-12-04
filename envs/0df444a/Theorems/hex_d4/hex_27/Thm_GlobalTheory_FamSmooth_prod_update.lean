-- Prove2me | Theorems.hex_d4.hex_27.Thm_GlobalTheory_FamSmooth_prod_update
-- name    : GlobalTheory.FamSmooth.prod_update
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:52:39.004735+00:00
-- url     : https://prove2.me/theorems/d42753da-645a-576e-b054-06249d59607a
-- title:
--   Fam Smooth: prod update
-- statement:
--   The Fam Smooth construction uses the prod update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SmoothVecHeadOfDerivativeFamily.lean#L158-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SmoothVecHeadOfDerivativeFamily.lean#L158-L171

import Mathlib
import Definitions.hex_ca.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorsModerateGrowthSmoothFrechetRep
import Definitions.hex_6e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmoothVecHeadOfDerivativeFamily
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum GlobalTheory.TypeSum.SmoothFrechet
open scoped ContDiff
open GlobalTheory GlobalTheory.FamSmooth
variable {n k : ℕ}

theorem GlobalTheory.FamSmooth.prod_update (Xs : Fin k → Mx n) (t : Fin k → ℝ) (i : Fin k) (s : ℝ) :
    ((facs Xs).map (· (Function.update t i s))).prod =
      (((facs Xs).map (· t)).take i).prod * NormedSpace.exp (s • Xs i) *
        (((facs Xs).drop (i + 1)).map (· t)).prod := by sorry
