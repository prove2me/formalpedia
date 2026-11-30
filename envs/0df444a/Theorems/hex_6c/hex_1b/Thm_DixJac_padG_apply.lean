-- Prove2me | Theorems.hex_6c.hex_1b.Thm_DixJac_padG_apply
-- name    : DixJac.padG_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:30:44.861993+00:00
-- url     : https://prove2.me/theorems/6c1b8609-8b08-56c4-884e-110d6da7bd0c
-- title:
--   Dix Jac: pad G apply
-- statement:
--   The Dix Jac construction uses the pad G apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Pad.lean#L50-L52
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Pad.lean#L50-L52

module
public import Definitions.hex_b1.hex_9a.Def_DixJac_Main
public import Definitions.hex_9a.hex_88.Def_DixJac_Pad
set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial JacobianConjecture
open DixJac
variable {K : Type*} [Field K] {n : ℕ}

theorem DixJac.padG_apply (hn : 3 ≤ n) (u : Fin 3 ⊕ Fin (n - 3)) :
    padG (K := K) hn (padEquiv hn u) = padCoord hn u := by sorry
