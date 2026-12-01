-- Prove2me | Theorems.hex_8e.hex_ed.Thm_KKPSpectral_BN_dotProduct_mulVec_adjMatrix_eq_zero_of_supported_on_nonedge
-- name    : KKPSpectral.BN.dotProduct_mulVec_adjMatrix_eq_zero_of_supported_on_nonedge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:50:10.636492+00:00
-- url     : https://prove2.me/theorems/8eed5b87-ca67-5787-a076-330ddf4597ab
-- title:
--   BN: dot Product mul Vec adj Matrix eq zero of supported on nonedge
-- statement:
--   The adjacency quadratic form vanishes on vectors supported on a nonedge.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L51-L62
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L51-L62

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

theorem KKPSpectral.BN.dotProduct_mulVec_adjMatrix_eq_zero_of_supported_on_nonedge
    {i j : V} (hij : i ≠ j) (hna : ¬ G.Adj i j) {x : V → ℝ}
    (hx : ∀ v, v ∉ ({i, j} : Finset V) → x v = 0) :
    x ⬝ᵥ G.adjMatrix ℝ *ᵥ x = 0 := by sorry

alias «BN».«dotProduct_mulVec_adjMatrix_eq_zero_of_supported_on_nonedge» := KKPSpectral.BN.dotProduct_mulVec_adjMatrix_eq_zero_of_supported_on_nonedge
