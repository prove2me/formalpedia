-- Prove2me | Theorems.hex_b5.hex_fe.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindCup_main
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_main
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T19:00:13.957168+00:00
-- url     : https://prove2.me/theorems/b5fe6297-7d29-56e0-b97b-b74f5828cbfb
-- title:
--   HodgeComputer lemma: gysinBindCup main
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_main` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinBindCup.lean

import Definitions.hex_0a.hex_09.Def_HodgeComputerFPT_GysinBindChartAPI
import Definitions.hex_9c.hex_3f.Def_HodgeComputerFPT_CechOmegaLiftAPI

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptGysinClass FptGysinBindChart
open FptCechOmegaLift hiding wt5 wt5_le_two

theorem HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_main :
    H_dR_cup sU1xTK ⟨cov24⟩ 4 3
        (H_dR_support_to_H_dR (rfl : WM'_open.ι ≫ sU1xTK = sWM') ⟨cov24⟩ ⟨covWM'⟩ 4 gysinClassM')
        (H_dR_pullback prodDataU1xTK.h₂ ⟨cov24⟩ hTK_cov 3 omegaR_TK) =
      H_dR_equiv sU1xTK ⟨cov24⟩ cov24 7
        ((cechDeRhamComplex sU1xTK cov24).mkH 7 bridge6Cocycle bridge6Cocycle_closed) := by
  sorry
