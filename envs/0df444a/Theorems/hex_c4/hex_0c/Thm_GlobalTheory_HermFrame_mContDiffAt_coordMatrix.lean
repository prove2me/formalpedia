-- Prove2me | Theorems.hex_c4.hex_0c.Thm_GlobalTheory_HermFrame_mContDiffAt_coordMatrix
-- name    : GlobalTheory.HermFrame.mContDiffAt_coordMatrix
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:06:16.123245+00:00
-- url     : https://prove2.me/theorems/c40c2750-4bc5-5733-8dee-51d53643f2f8
-- title:
--   Herm Frame: m Cont Diff At coord Matrix
-- statement:
--   The Herm Frame construction uses the m Cont Diff At coord Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernCurvatureInvOneSubConjMulTransposeAtZero.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernCurvatureInvOneSubConjMulTransposeAtZero.lean#L47-L49

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_7e.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernCurvatureInvOneSubConjMulTransposeAtZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.HermFrame
open Matrix Filter Topology
variable {n : ℕ} {a b : Type*}

theorem GlobalTheory.HermFrame.mContDiffAt_coordMatrix (f : a → b → Fin n) (w : ReciprocityTheory.L2DbarEstimates.V n) :
    MContDiffAt 2 (fun u : ReciprocityTheory.L2DbarEstimates.V n => Matrix.of fun i j => u (f i j)) w := by sorry
