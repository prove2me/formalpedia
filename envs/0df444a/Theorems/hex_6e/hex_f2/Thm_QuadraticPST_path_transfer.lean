-- Prove2me | Theorems.hex_6e.hex_f2.Thm_QuadraticPST_path_transfer
-- name    : QuadraticPST.path_transfer
-- status  : Proved
-- author  : @frederico.cancado
-- created : 2026-12-19T01:36:56.485213+00:00
-- url     : https://prove2.me/theorems/6ef22cc3-0790-5750-96bf-b967b247ebf3
-- title:
--   Transfer on the scaled Krawtchouk path
-- statement:
--   For a natural number $d$ and a positive real $t$, let $J_d$ have successive off-diagonal weights $\sqrt{j(d+1-j)}$. With $e_0,e_d$ the endpoint coordinate vectors,
--   $$
--   \exp\!\left(-i\frac{\pi}{2t}(tJ_d)\right)e_0=(-i)^d e_d.
--   $$
--   The phase and time give the precise transfer identity used in a realization with singleton ends.
-- source:
--   Cançado, Coutinho and Jung Spier (2026), Hexagon 2612.02692v1, p. 3, Proposition 2.1, endpoint transfer. https://github.com/frederico-cancado/quadraticPST/blob/8f0e64b582368ae7b08c6829145a46536c97c645/Paper.lean#L281-L285

import Definitions.hex_a2.hex_06.Def_QuadraticPSTModels
open Matrix Finset Asymptotics Filter Topology
open QuadraticPST

theorem QuadraticPST.path_transfer (d : ℕ) (t : ℝ) (ht : 0 < t) :
    (NormedSpace.exp (((-Complex.I) * ((Real.pi / (2*t) : ℝ) : ℂ)) •
      ((t : ℂ) • ((J d).map Complex.ofRealHom)))).mulVec
      (Pi.single 0 1) = (-Complex.I)^d • (Pi.single (Fin.last d) 1 : Fin (d+1) → ℂ) := by sorry
