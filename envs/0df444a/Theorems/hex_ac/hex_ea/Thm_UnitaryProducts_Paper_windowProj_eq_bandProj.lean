-- Prove2me | Theorems.hex_ac.hex_ea.Thm_UnitaryProducts_Paper_windowProj_eq_bandProj
-- name    : UnitaryProducts.Paper.windowProj_eq_bandProj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:23:26.156191+00:00
-- url     : https://prove2.me/theorems/aceaae46-5bc0-4799-ad62-49238b627fac
-- title:
--   Paper: window Proj eq band Proj
-- statement:
--   A window projector is the index-set projector of the indices it selects: the spectral
--   projector $P_{[m-c, m+c]}(A)$ is `bandProj S A` for `S` the indices with eigenvalue in the
--   interval. The proof of the unnumbered endpoint-transfer estimate uses it to move from intervals to
--   index sets.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/BandTransfer.lean#L69-L76
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/BandTransfer.lean#L69-L76

module
public import Definitions.hex_bc.hex_d7.Def_UnitaryProducts_Spectral_EndpointTransfer
public import Definitions.hex_d4.hex_e6.Def_UnitaryProducts_Spectral_BandTransfer
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Set Filter
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]

theorem UnitaryProducts.Paper.windowProj_eq_bandProj {A : 𝕄} (hA : A.IsHermitian) {S : Finset (Fin d)} {m c : ℝ}
    (hmem : ∀ i, i ∈ S ↔ |hA.eigenvalues i - m| ≤ c) :
    UnitaryProducts.windowProj m c A = bandProj S A := by sorry
