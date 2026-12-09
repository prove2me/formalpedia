-- Prove2me | Theorems.hex_d3.hex_79.Thm_PPSLattice_FiniteCoins_construction46FiniteSkEnc_eventApprox
-- name    : PPSLattice.FiniteCoins.construction46FiniteSkEnc_eventApprox
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T00:49:24.669728+00:00
-- url     : https://prove2.me/theorems/d379d633-d0a5-5a9c-a110-a205c79c363d
-- title:
--   Explicit statistical transfer from finite PPS encryption to the original Construction 4.6 law
-- statement:
--   For every canonical CRS matrix, arbitrary master key, recipient and payload, each event probability of the concrete finite encryption law differs from the ideal encryption law by at most (n + 10d + 2nλ + 3λ) times 2 to the power −λ, where d is the CRS column count.
-- source:
--   Construction 4.6 and Figure 1 of Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_f2.hex_21.Def_PPSLattice_ActualFiniteConstruction46
import Definitions.hex_3f.hex_04.Def_PPSLattice_EventApprox
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Theorems.hex_57.hex_46.Thm_PPSLattice_FiniteCoins_finiteSmudging_properties
import Theorems.hex_f7.hex_9d.Thm_PPSLattice_FiniteCoins_finiteGuardTag_properties
import Theorems.hex_5b.hex_94.Thm_PPSLattice_FiniteCoins_pmf_acceptance_coins_modulo_le
open QAlgorithms.Complexity
open scoped ENNReal
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

theorem construction46FiniteSkEnc_eventApprox (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (lam N : ℕ) (hN : 1 ≤ N) (hGuard : 4*P.B lam N+3 < P.q lam N)
    (A : Matrix (Fin (P.n lam N)) (Fin (Nat.clog 2 N*P.m lam N)) (ZMod (P.q lam N)))
    (msk : Str) (i : ℕ) (mu : Str) :
    let n := P.n lam N
    let d := Nat.clog 2 N*P.m lam N
    EventApprox (construction46FiniteSkEnc P K F G (lam,N,encMat (P.q lam N) A,msk,i,mu))
      ((construction46 P K sC H F G).skEnc lam N (encMat (P.q lam N) A) msk i mu)
      ((↑(n+10*d+2*n*lam+3*lam) : ℝ≥0∞)*ENNReal.ofReal (1/(2:ℝ)^lam)) := by sorry

end PPSLattice.FiniteCoins
