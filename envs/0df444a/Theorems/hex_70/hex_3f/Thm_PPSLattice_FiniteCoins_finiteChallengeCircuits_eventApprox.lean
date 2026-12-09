-- Prove2me | Theorems.hex_70.hex_3f.Thm_PPSLattice_FiniteCoins_finiteChallengeCircuits_eventApprox
-- name    : PPSLattice.FiniteCoins.finiteChallengeCircuits_eventApprox
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T01:33:12.873692+00:00
-- url     : https://prove2.me/theorems/703fae6f-e252-5c55-aff0-915af66cc682
-- title:
--   Statistical bound for finite Figure 1 circuits before garbling
-- statement:
--   The exact fair-coin compiler inputs approximate the original Figure 1 law on canonical CRS words. The same event error holds after applying any fixed circuit compiler and averaging over any independent payload law.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, Figure 1 and Hybrids 3–4.

import Definitions.hex_99.hex_a1.Def_PPSLattice_ComputationalHybridEndpoints
import Definitions.hex_f2.hex_21.Def_PPSLattice_ActualFiniteConstruction46
import Definitions.hex_3f.hex_04.Def_PPSLattice_EventApprox
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
open QAlgorithms.Complexity PPSLattice PPSLattice.FiniteCoins
open scoped ENNReal
set_option autoImplicit false

theorem PPSLattice.FiniteCoins.finiteChallengeCircuits_eventApprox (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (lam N i : ℕ) (hN : 1 ≤ N) (hGuard : 4*P.B lam N+3 < P.q lam N)
    (A : Matrix (Fin (P.n lam N)) (Fin (Nat.clog 2 N*P.m lam N)) (ZMod (P.q lam N))) (muLaw : PMF Str) :
    EventApprox
      (muLaw.bind (fun mu => (preparedHardwireLaw (sourcePreparedSkEnc P)
        (lam,N,encMat (P.q lam N) A,[],i,mu)).map K))
      (ppsChallengeCircuits P K lam N i (encMat (P.q lam N) A) muLaw)
      ((↑(P.n lam N + 10*(Nat.clog 2 N*P.m lam N) + 2*P.n lam N*lam + 3*lam) : ℝ≥0∞)*
        ENNReal.ofReal (1/(2:ℝ)^lam)) := by sorry
