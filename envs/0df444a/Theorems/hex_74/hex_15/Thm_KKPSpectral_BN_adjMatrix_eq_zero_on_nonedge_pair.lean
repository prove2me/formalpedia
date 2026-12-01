-- Prove2me | Theorems.hex_74.hex_15.Thm_KKPSpectral_BN_adjMatrix_eq_zero_on_nonedge_pair
-- name    : KKPSpectral.BN.adjMatrix_eq_zero_on_nonedge_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:50:07.963776+00:00
-- url     : https://prove2.me/theorems/74154459-933d-5e92-9920-8b3f78d7ab68
-- title:
--   BN: adj Matrix eq zero on nonedge pair
-- statement:
--   The principal 2x2 submatrix of the adjacency matrix on a nonedge is
--   identically zero.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L35-L48
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L35-L48

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_3c.hex_73.Def_KKPSpectral_BN_Definition
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Definitions.hex_f3.hex_b7.Def_KKPSpectral_BN_Spectral_Interlace
set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem KKPSpectral.BN.adjMatrix_eq_zero_on_nonedge_pair {i j : V} (hij : i ≠ j) (hna : ¬ G.Adj i j)
    {a b : V} (ha : a ∈ ({i, j} : Finset V)) (hb : b ∈ ({i, j} : Finset V)) :
    G.adjMatrix ℝ a b = 0 := by sorry

alias «BN».«adjMatrix_eq_zero_on_nonedge_pair» := KKPSpectral.BN.adjMatrix_eq_zero_on_nonedge_pair
