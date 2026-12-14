-- Prove2me | Theorems.hex_ab.hex_ec.Thm_CongruencyTURam_CallS_sim_runBounded
-- name    : CongruencyTURam.CallS.sim_runBounded
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-14T21:16:46.615783+00:00
-- url     : https://prove2.me/theorems/abecff95-8c3e-5d7b-bab3-382ddef35591
-- title:
--   Strided multi-call RAM interpreter for arbitrary execution budgets
-- statement:
--   For any fixed program P satisfying RunBounded P noOracle noCoins J K q 0 with arbitrary budget K, CallS.sim w P simulates P inside any stride-separated host region base + stride*j, preserving all host registers outside that slot and completing within (K+1)(3|P|+20)+4 steps.
-- source:
--   Auxiliary result for the Lean formalization of Lemma 25 in Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The implementation and its verification are original to this formalization.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_9f.hex_46.Def_CongruencyTU_RamToolkit
import Definitions.hex_a9.hex_64.Def_CongruencyTU_M03Machine
import Definitions.hex_8a.hex_40.Def_CongruencyTU_M03RowRam

open CongruencyTU CongruencyTURam
set_option autoImplicit false

theorem CongruencyTURam.CallS.sim_runBounded {B : ℤ} {P : Program} {J : List ℤ} {K : ℕ}
    {q : Polynomial ℕ} (hP : RunBounded P noOracle noCoins J K q 0)
    {w stride base : ℕ} {r : ℕ → ℤ} (hr : Bounded B r) (hb : r w = base)
    (hs : r (w + 7) = stride) (hs1 : 1 ≤ stride) (hwb : w + 8 ≤ base)
    (hin : CallS.Match stride base r (initState J).reg)
    (hB : (base : ℤ) + (stride : ℤ) * (2 ^ q.eval (bitSize J) + Call.mag P) ≤ B) :
    Runs (Bounded B) (CallS.sim w P) r
      (fun r' => Bounded B r' ∧ CallS.Match stride base r' (run P noOracle noCoins J K).reg ∧
        CallS.Keep w stride base r r') ((K + 1) * (3 * P.length + 20) + 4) := by sorry
