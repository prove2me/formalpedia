-- Prove2me | Theorems.hex_61.hex_60.Thm_CongruencyTURam_M03P_main_ok
-- name    : CongruencyTURam.M03P.main_ok
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-13T17:19:15.136381+00:00
-- url     : https://prove2.me/theorems/6160b54c-e770-59b3-a9b0-91df3c3891e0
-- title:
--   Execution of the two-call integer RAM host for Lemma 25
-- statement:
--   Given successful runs of the two guest LP calls with encoded points x and y, and the specified bounds for the guest and host arithmetic, the host terminates within its instruction budget. It returns a block of length two containing dᵀy and dᵀy + m − |R|. The second call uses the cut bound m − |R| − dᵀx.
-- source:
--   Auxiliary result for the Lean formalization of Lemma 25 in Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The implementation and its verification are original to this formalization.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_c0.hex_a5.Def_CongruencyTU_Appendable
import Definitions.hex_e7.hex_5d.Def_CongruencyTU_Pattern
import Definitions.hex_9f.hex_46.Def_CongruencyTU_RamToolkit
import Definitions.hex_58.hex_82.Def_CongruencyTU_M03Data
import Definitions.hex_a9.hex_64.Def_CongruencyTU_M03Machine

open Matrix CongruencyTU CongruencyTU.M03 CongruencyTURam CongruencyTURam.M03P CongruencyTURam.Call

theorem CongruencyTURam.M03P.main_ok {P : Program} {p q : Polynomial ℕ} {Q : RInst} {d x y : Fin Q.n → ℤ}
    {E : Env} (hB : Big E (layout Q) (input Q d))
    (h1 : DetRunOK P (J₁ Q) p q) (h2 : DetRunOK P (J₂ Q d (width Q - d ⬝ᵥ x)) p q)
    (out1 : ∃ t, detOut P (J₁ Q) p = 2 :: (encVec x ++ t))
    (out2 : ∃ t, detOut P (J₂ Q d (width Q - d ⬝ᵥ x)) p = 2 :: (encVec y ++ t))
    (e1 : Enough E (layout Q).b1 P q (J₁ Q))
    (e2 : Enough E (layout Q).b2 P q (J₂ Q d (width Q - d ⬝ᵥ x)))
    (dx : DotBounds E d x) (dy : DotBounds E d y) (cut : |width Q - d ⬝ᵥ x| ≤ E.V) :
    Runs (Fits E.Bb) (main P) (initState (input Q d)).reg
      (fun r => r 0 = 2 ∧ r 1 = d ⬝ᵥ y ∧ r 2 = d ⬝ᵥ y + width Q) (cost P p Q d x) := by sorry
