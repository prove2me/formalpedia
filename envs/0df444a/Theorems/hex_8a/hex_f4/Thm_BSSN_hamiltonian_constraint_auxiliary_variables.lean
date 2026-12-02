-- Prove2me | Theorems.hex_8a.hex_f4.Thm_BSSN_hamiltonian_constraint_auxiliary_variables
-- name    : BSSN.hamiltonian_constraint_auxiliary_variables
-- status  : Proved
-- author  : @LG
-- created : 2026-11-27T13:56:58.977433+00:00
-- url     : https://prove2.me/theorems/8af40ca3-113a-513c-95eb-ed36b6246ac1
-- title:
--   The K-sector of the Hamiltonian constraint in auxiliary variables: K_ij K^ij = A_ij A^ij + (1/3) K^2 (goal)
-- statement:
--   Goal: the quadratic identity K_ij K^ij = A_ij A^ij + (1/3) K^2, where K = gamma^ij K_ij and A_ij = K_ij - (1/3) gamma_ij K is the auxiliary variable.  This turns the K-sector of the source's Hamiltonian constraint 'R - KijKij + K^2 = 0' into its auxiliary-variable form: with the constraint, R - A_ij A^ij + (2/3) K^2 = 0.  Route: expand tr(gamma^-1 K gamma^-1 K^T) with K = A + (1/3) gamma K into four terms; the two cross terms vanish - one by tracelessness of A (collapse gamma^-1 A gamma^-1 gamma = gamma^-1 A and use gamma^ij A_ij = 0), the other by the transpose identity gTrace gamma A^T = gTrace gamma A - and the last term gives K^2/3 by the trace-3 identity gamma^ij gamma_ij = 3.
-- source:
--   Wikipedia, BSSN formalism, https://en.wikipedia.org/wiki/BSSN_formalism (source of the quoted statements, reproduced verbatim in the definition file) (the Hamiltonian constraint 'R−KijKij+K2=0'; 'In the BSSN formalism, the ADM equations are modified by introducing auxiliary variables.')

import Mathlib
import Definitions.hex_42.hex_5d.Def_BSSN

/-!
The BSSN formalism, goal: the K-sector of the source's Hamiltonian constraint
"R−KijKij+K2=0" in auxiliary variables — the quadratic identity
K_ij K^ij = A_ij A^ij + (1/3) K^2, so that with R − K_ij K^ij + K^2 = 0 the
constraint reads R − A_ij A^ij + (2/3) K^2 = 0.
-/

namespace BSSN

theorem hamiltonian_constraint_auxiliary_variables (D : BSSN.BSSNData) :
    BSSN.KijKij D = BSSN.AijSq D + (BSSN.traceK D) ^ 2 / 3 := by sorry

end BSSN
