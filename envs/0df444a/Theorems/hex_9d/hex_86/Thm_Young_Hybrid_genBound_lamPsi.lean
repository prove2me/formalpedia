-- Prove2me | Theorems.hex_9d.hex_86.Thm_Young_Hybrid_genBound_lamPsi
-- name    : Young.Hybrid.genBound_lamPsi
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:04.43774+00:00
-- url     : https://prove2.me/theorems/9d8663ec-6e7c-5f78-9cfe-7d7a3585034c
-- title:
--   Twisted family at level Q inside the family at level Qp
-- statement:
--   The twisted family at level $Q$ sits inside the family at level $Qp$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `MonoQ`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/MonoQ.lean#L153-L201

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open Young
open Young.Hybrid
variable {k : ℕ} {Θ : ThetaSel}

theorem Young.Hybrid.genBound_lamPsi {Q T N D : ℝ} {p : ℕ} (hp : p.Prime) (hpk : ¬ p ∣ k)
    {ψ : DirichletCharacter ℂ p} (hψ : ψ.IsPrimitive) (h : YoungBound Θ (Q * p) k T N D) :
    GenBound ((moduli Q k).filter (fun q ↦ ¬ p ∣ q)) k T N (lamPsi Θ ψ) D := by sorry
