-- Prove2me | Theorems.hex_6a.hex_06.Thm_TransducerLCU_uniformRealQSVTPhases
-- name    : TransducerLCU.uniformRealQSVTPhases
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-12-12T19:50:42.702428+00:00
-- url     : https://prove2.me/theorems/6a0690d7-f597-58cf-b3ba-d2223cae7221
-- title:
--   Uniform real-polynomial QSVT phases independent of the oracle
-- statement:
--   For a real polynomial of degree $n\ge1$ with parity $n$ and absolute value bounded by one on $[-1,1]$, there is a single sequence of $n$ QSVT phases that works for every finite-dimensional signal unitary and pair of orthogonal signal projectors. For every projected singular-value decomposition the circuit using these phases and their negatives realizes the given real singular-value transformation, with the appropriate initial and final projections for the parity. The phases are chosen before the signal unitary and projectors so they can be used in a uniform oracle circuit.
-- source:
--   https://arxiv.org/abs/1806.01838v1, Corollaries 8, 10, and 18 and Theorem 17. This strengthens the quantifier order in QSVT19.Main.corollary_18. The auxiliary proof is adapted from Mrnaiq, Prove2Me submission 705d04a7-660c-4078-bd64-b03557a0ca1c (Apache-2.0).

import Definitions.hex_5f.hex_de.Def_QSVT19_Main_Setting

open Polynomial Matrix QAlgorithms QSVT19.Main

theorem TransducerLCU.uniformRealQSVTPhases (n : ℕ) (hn : 1 ≤ n) (PR : ℝ[X]) (hdeg : PR.natDegree = n) (hpar : QAlgorithms.HasParity (PR.map Complex.ofRealHom) n) (hbd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |PR.eval x| ≤ 1) :
    ∃ Φ : Fin n → ℝ, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (U Proj Projt : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hProj : IsStarProjection Proj) (hProjt : IsStarProjection Projt),
      ∀ S : ProjUnitarySVD U Proj Projt, (Odd n → svtOdd (fun x : ℝ => ((PR.eval x : ℝ) : ℂ)) S = plusBra Projt * ctrlSel (altPhaseSeq U Proj Projt Φ) (altPhaseSeq U Proj Projt (-Φ)) * plusKet Proj) ∧ (Even n → svtEven (fun x : ℝ => ((PR.eval x : ℝ) : ℂ)) S = plusBra Proj * ctrlSel (altPhaseSeq U Proj Projt Φ) (altPhaseSeq U Proj Projt (-Φ)) * plusKet Proj) := by sorry
