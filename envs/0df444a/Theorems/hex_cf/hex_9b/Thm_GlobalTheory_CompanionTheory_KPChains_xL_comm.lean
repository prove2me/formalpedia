-- Prove2me | Theorems.hex_cf.hex_9b.Thm_GlobalTheory_CompanionTheory_KPChains_xL_comm
-- name    : GlobalTheory.CompanionTheory.KPChains.xL_comm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:28:21.544127+00:00
-- url     : https://prove2.me/theorems/cf9b881d-09a2-59c4-9c1e-54d7d87e2e18
-- title:
--   KPChains: x L comm
-- statement:
--   The KPChains construction uses the x L comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundarySquareLeviReal.lean#L198-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundarySquareLeviReal.lean#L198-L252

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_85.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SgMulSelf
import Definitions.hex_db.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundarySquareLeviReal
import Theorems.hex_9a.hex_14.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_cp_jacobi
import Theorems.hex_f4.hex_d3.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_d_sq
import Theorems.hex_a1.hex_3e.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_sum_cp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KPChains
open GlobalTheory.CompanionTheory.RealMult (cp Pair2)
open GlobalTheory.CompanionTheory.RealMult.BdSqProof (d_sq cp_jacobi sum_cp)
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.KPChains.xL_comm {E1 E2 : Fin n → Fin n → Module.End ℂ V} (h : Pair2 E1 E2) (i j : Lt n) :
    xL E1 E2 i * xL E1 E2 j - xL E1 E2 j * xL E1 E2 i = ∑ k, cstL i j k • xL E1 E2 k := by sorry
