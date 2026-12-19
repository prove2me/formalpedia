-- Prove2me | Theorems.hex_c3.hex_3c.Thm_ProperEqExtensive_theorem_5_7
-- name    : ProperEqExtensive.theorem_5_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:53.523933+00:00
-- url     : https://prove2.me/theorems/c33c02fa-8b43-5db2-b058-f60dbdd2c5da
-- title:
--   Theorem 5.7 — computing an exact normal-form proper equilibrium of an extensive-form game is in FIXP_a, PPAD (polymatrix), PLS (potential) and CLS (polymatrix potential)
-- statement:
--   In extensive-form games, the problem of computing an exact normal-form proper equilibrium is in (1) FIXP$_a$ for general games, (2) PPAD for polymatrix games, (3) PLS for potential games and (4) CLS for polymatrix potential games. In (1), (3), (4) the problem is: given the game and a rational $\delta>0$, output a rational profile within Euclidean distance $\delta$ of an exact normal-form proper equilibrium (§2.2.2); in (2) it is: output an exact rational normal-form proper equilibrium. Membership means total and polynomial-time reducible to the class's complete problem, without efficient verification (Remark 2.9).
--
--   Differences from the source:
--   - encoding: an extensive-form game → players' tree-form decision problems and leaf terms (rational chance-weighted payoffs, one sequence per player), in binary; reason: the paper fixes no encoding; leaf terms are the sequence-form representation of the game tree, of size linear in it
--   - reading: "computing an exact normal-form proper equilibrium" in FIXP_a, PLS, CLS → output a rational profile δ-near an exact normal-form proper equilibrium, rational δ > 0 an input; reason: §2.2.2 defines the computational problem as δ-near an exact equilibrium; FIXP_a's complete problem is δ-near; clause (4) is derived from (2) and (3)
--   - reading: "computing an exact normal-form proper equilibrium" in PPAD → output an exact rational normal-form proper equilibrium; reason: the PPAD proof (Lemmas 5.3-5.5 and p. 16) finds an exact equilibrium
--   - reading: PLS and CLS (not defined in the paper) → total search problems reducing to LocalOpt resp. Continuous-LocalOpt, without efficient verification; reason: standard complete problems (Johnson–Papadimitriou–Yannakakis 1988; Daskalakis–Papadimitriou 2011; Fearnley et al. 2023) with Remark 2.9's convention
--   - reading: polymatrix; potential games → u_i = Σ_{j≠i} x_iᵀA_{ij}x_j on the strategy polytopes; an exact potential on pure profiles; reason: p. 14 definition; standard exact potential
-- source:
--   Zhang, Anagnostides, Fragkia, Balcan and Sandholm, The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games, arXiv:2602.10096v1, Theorem 5.7, p. 15 (PDF 17)

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive

/-- arXiv:2602.10096v1, Theorem 5.7, p. 15 (PDF 17): in extensive-form games, computing an exact
normal-form proper equilibrium is in (1) FIXP_a for general games (`δ`-near output), (2) PPAD for
polymatrix games (exact rational output), (3) PLS for potential games and (4) CLS for polymatrix
potential games (`δ`-near output). Membership is in the paper's sense: total, and polynomial-time
reducible to the class's complete problem, with no efficient-verification requirement
(Remark 2.9). -/
theorem theorem_5_7 :
    InFIXPa (nearPEProblem fun _ => True) ∧
    InPPAD (exactPEProblem EFG.IsPolymatrix) ∧
    InPLS (nearPEProblem EFG.IsPotential) ∧
    InCLS (nearPEProblem fun Γ => Γ.IsPolymatrix ∧ Γ.IsPotential) := by sorry

end ProperEqExtensive
