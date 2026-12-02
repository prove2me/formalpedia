-- Prove2me | Theorems.hex_70.hex_2a.Thm_UnitaryProducts_Corrector_frameBound_center_pi
-- name    : UnitaryProducts.Corrector.frameBound_center_pi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:22:00.722772+00:00
-- url     : https://prove2.me/theorems/702a450f-8c3b-5cc1-8501-3fff4f50f3c8
-- title:
--   Corrector: frame Bound center pi
-- statement:
--   The value $c_0=(\pi-2)/(2\pi^2)$ of the constant $c_0$ of Theorem 4.2 at width $\pi$ and, with
--   `frameBound_frameLip_pi`, $\mathcal N(\pi/2)=(4-\pi)/\pi^2$; they enter the coefficients of
--   Theorem A.
--
--   Reading the statement against the paper:
--   * `frameBound` is $\mathcal N$ on $[0,2\pi)$, and $1/(2\pi)-1/\pi^2=(\pi-2)/(2\pi^2)$.
--
--   The proof follows the paper's: the half-angle identity $\cot(x/4)-\cot(x/2)=1/\sin(x/2)$ gives
--   $\mathcal N(x)-\mathcal N(x/2)/2=1/(2x\sin(x/2))-1/x^2$ (`two_frameMult_sub_half_pi`), evaluated at
--   $x=\pi$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/EndpointConstants.lean#L72-L80
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/EndpointConstants.lean#L72-L80

module
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Definitions.hex_b3.hex_4f.Def_UnitaryProducts_Corrector_FrameBounds
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
set_option autoImplicit true
@[expose] public section
public section
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector

theorem UnitaryProducts.Corrector.frameBound_center_pi : frameBound π-frameBound (π/2)/2=1/(2*π)-1/π^2 := by sorry
