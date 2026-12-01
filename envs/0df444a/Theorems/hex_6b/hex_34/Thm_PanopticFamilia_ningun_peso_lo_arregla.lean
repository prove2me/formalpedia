-- Prove2me | Theorems.hex_6b.hex_34.Thm_PanopticFamilia_ningun_peso_lo_arregla
-- name    : PanopticFamilia.ningun_peso_lo_arregla
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:06:24.446739+00:00
-- url     : https://prove2.me/theorems/6b34d7b3-2e06-5b46-a552-10e7d1c5bc34
-- title:
--   Panoptic Familia: ningun peso lo arregla
-- statement:
--   **Ninguna elección de pesos quita el incentivo a duplicar.**
--
--   Cuantificado sobre `a` y `b`: para todo par de pesos, cualquier duplicado mejor
--   que la nota actual la sube. No hay ponderación que arregle esto, porque el
--   problema no está en cuánto castigas los errores sino en que un duplicado no
--   cuenta como error. La cura tiene que cambiar la regla de conteo.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticFamilia.lean#L86-L90
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticFamilia.lean#L86-L90

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_3e.hex_d8.Def_PanopticFamilia
set_option autoImplicit true
open PanopticFamilia

theorem PanopticFamilia.ningun_peso_lo_arregla (s v : ℝ) (n fp fn : ℕ) :
    ∀ a b : ℝ, 0 < den a b n fp fn → m a b s n fp fn < v →
      m a b s n fp fn < m a b (s + v) (n + 1) fp fn := by sorry
