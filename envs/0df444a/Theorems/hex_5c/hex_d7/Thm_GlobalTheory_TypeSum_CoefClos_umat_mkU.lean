-- Prove2me | Theorems.hex_5c.hex_d7.Thm_GlobalTheory_TypeSum_CoefClos_umat_mkU
-- name    : GlobalTheory.TypeSum.CoefClos.umat_mkU
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:56:03.871457+00:00
-- url     : https://prove2.me/theorems/5cd72ebe-2a4d-5bc8-a405-22ef2b708c76
-- title:
--   Coef Clos: umat mk U
-- statement:
--   The Coef Clos construction uses the umat mk U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/RightDerivativeRelationOfLocallyUniformLimit.lean#L48-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/RightDerivativeRelationOfLocallyUniformLimit.lean#L48-L48

import Mathlib
import Definitions.hex_cc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotMemOfMulExp
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_61.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RightDerivativeRelationOfLocallyUniformLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped Topology ContDiff
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CoefClos
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.TypeSum.CoefClos.umat_mkU (g : Mx n) (hg : g ∈ UJset ε) : umat (mkU g hg) = g := by sorry
