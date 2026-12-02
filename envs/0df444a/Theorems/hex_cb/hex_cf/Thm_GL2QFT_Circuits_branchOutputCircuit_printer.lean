-- Prove2me | Theorems.hex_cb.hex_cf.Thm_GL2QFT_Circuits_branchOutputCircuit_printer
-- name    : GL2QFT.Circuits.branchOutputCircuit_printer
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T11:28:52.412937+00:00
-- url     : https://prove2.me/theorems/cbcf1d39-1ef8-5d76-bf42-057340db9749
-- title:
--   Polynomial-time printer for the explicit branch circuit
-- statement:
--   There is a single polynomial-time classical algorithm that reads the supplied binary field-data description and unary precision parameter, and prints the wire count and Clifford+T instructions of the explicit branch-output circuit. More precisely, for some adequate loop-fuel choice $N(D,k)$,
--   $$B(\operatorname{enc}(D)\mathbin{\|}1^k)=\operatorname{enc}(W(D))\mathbin{\|}\operatorname{encLayer}(C(D,N(D,k))).$$
--   Adequacy means that the fuel dominates the field-word length, extension degree, label width, and binary length of $q-2$. The gate program is fixed by the imported definition: sixteen field operations, two zero tests, an exceptional-case selector, controlled copies, and reversal of the workspace computation. This theorem concerns uniform generation of that concrete circuit; its action and gate bound are established separately. The printer must run in polynomial time on every binary string, including malformed descriptions.
-- source:
--   Quantum Fourier transform toolbox mission; explicit circuit for GL2QFT.Circuits.branchOutputBaseProgram_uniform.

import Definitions.hex_f3.hex_4d.Def_GL2QFT_Circuits_BranchOutputCircuit
set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.BranchOutputProgram BaseFieldProgramCoreRL BranchOutputArithmeticRL BranchOutputComputeRL BranchOutputCircuitRL

theorem GL2QFT.Circuits.branchOutputCircuit_printer :
    ∃ (N : FieldData → ℕ → ℕ) (build : Str → Str),
      PolyTimeComputable build ∧
      ∀ (D : FieldData) (k : ℕ), Ready D (N D k) ∧
        build (D.encData ++ encNat k)=encNat (width D) ++ encLayer (circuit D (N D k)) := by sorry
