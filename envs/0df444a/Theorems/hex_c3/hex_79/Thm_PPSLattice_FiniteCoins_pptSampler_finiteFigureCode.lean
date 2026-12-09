-- Prove2me | Theorems.hex_c3.hex_79.Thm_PPSLattice_FiniteCoins_pptSampler_finiteFigureCode
-- name    : PPSLattice.FiniteCoins.pptSampler_finiteFigureCode
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T01:32:23.275804+00:00
-- url     : https://prove2.me/theorems/c3794741-baf3-523e-b148-773acdfe259f
-- title:
--   Exact finite-coin polynomial-time sampling of Figure 1 hardwired codes
-- statement:
--   All fields of an exact hardwired Figure 1 input can be sampled from a finite fair tape in polynomial time. The sampler accepts the original encryption input encoding and returns the hardwired input word before circuit compilation.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, Figure 1 and Construction 4.6.

import Definitions.hex_f2.hex_21.Def_PPSLattice_ActualFiniteConstruction46
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_61.hex_0e.Def_PPSLattice_PPTSampler
open QAlgorithms.Complexity PPSLattice PPSLattice.FiniteCoins
set_option autoImplicit false

theorem PPSLattice.FiniteCoins.pptSampler_finiteFigureCode (P : Params) (c : ℕ) (hP : P.Valid c) :
    PPTSampler skEncInputCode (preparedHardwireLaw (sourcePreparedSkEnc P)) := by sorry
