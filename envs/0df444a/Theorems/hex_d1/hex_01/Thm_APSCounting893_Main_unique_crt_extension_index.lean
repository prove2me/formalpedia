-- Prove2me | Theorems.hex_d1.hex_01.Thm_APSCounting893_Main_unique_crt_extension_index
-- name    : APSCounting893.Main.unique_crt_extension_index
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:46:01.206699+00:00
-- url     : https://prove2.me/theorems/d101b062-5750-5201-aaf0-3fecf15aa065
-- title:
--   The unique CRT extension candidate below the old modulus
-- statement:
--   Let $M_B$ be the product of the odd primes at most $B$. Let $q$ be a prime outside this basis and let $0\le X<M_B$. For each trial residue $0\le i<q$, let $X_i$ be the actual canonical CRT representative with
--   $$
--   X_i\equiv X\pmod {M_B},\qquad X_i\equiv i\pmod q,\qquad 0\le X_i<M_Bq.
--   $$
--   There is exactly one successful trial:
--   $$
--   \exists!\,i<q,\qquad X_i<M_B.
--   $$
--   It is the trial $i=X\bmod q$.
--
--   This is the algebraic correctness of base extension by search and comparison. The statement includes the new prime two and the empty old prime basis.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, Lemma 4.4 and proof, p. 10, https://www.cs.rutgers.edu/~allender/papers/division.pdf: X is the unique candidate X_i less than the old modulus M.

import Definitions.hex_72.hex_c8.Def_APSCounting893_Main_CRTExtensionCandidates
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.unique_crt_extension_index (B q X : ℕ) (hq : q.Prime) (hfresh : q ∉ crtOddPrimeModuli B)
    (hX : X < crtOddPrimeProduct B) :
    ∃! i : ℕ,i < q ∧ crtExtensionCandidate B q X i < crtOddPrimeProduct B := by sorry
