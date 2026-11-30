-- Prove2me | Theorems.hex_91.hex_c6.Thm_SmaleNinth_matrix_native_call_ports
-- name    : SmaleNinth.matrix_native_call_ports
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T15:33:55.150893+00:00
-- url     : https://prove2.me/theorems/91c6fb88-1a81-5dee-a7f7-48fe6c58696b
-- title:
--   Stage a dense ordered-field matrix for a native RAM subroutine
-- statement:
--   A fixed-access relocatable fragment prepares the raw scalar and dimension tape descriptors for a dense matrix already stored in the caller. It preserves all scalars and works in time polynomial in the two matrix dimensions, with room for the complete matrix and dimension packet.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Optimization/LinearProgramming/RAM/CallableRawTapes.lean

import Definitions.hex_fb.hex_8a.Def_OAILP_RAM_CallableRawTapes
import Definitions.hex_6a.hex_c1.Def_OAILP_RAM_CallableScopedAccess
import Definitions.hex_66.hex_45.Def_OAILP_Geometry_GramEncoding
import Definitions.hex_ac.hex_b1.Def_OAILP_Geometry_UniformTable
import Mathlib.Algebra.Polynomial.Eval.Defs

open Matrix OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open OAI.Optimization.LinearProgramming.Geometry

theorem SmaleNinth.matrix_native_call_ports {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∃ (g : Fragment) (clock : Polynomial ℕ), g.FixedAccess ∧
      ∀ (h n src : ℕ) (A : Matrix (Fin h) (Fin n) K) (native caller : Memory K),
      caller.index 200 = h → caller.index 201 = n → caller.index 202 = src →
      uniformRect h n src caller = A →
      ∃ out, g.Run (fun _ : K => True) (Odd.memory native caller) (clock.eval (h+n))
          (Odd.memory native out) ∧
        RawTapes out src 512 (h*n+2) (encodedGramInput A) [h,n] ∧ out.index 153 = 0 := by sorry
