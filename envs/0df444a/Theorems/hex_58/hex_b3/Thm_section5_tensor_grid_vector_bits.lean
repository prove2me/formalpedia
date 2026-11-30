-- Prove2me | Theorems.hex_58.hex_b3.Thm_section5_tensor_grid_vector_bits
-- name    : section5_tensor_grid_vector_bits
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T19:58:47.539836+00:00
-- url     : https://prove2.me/theorems/58b3dc4a-e1ff-4976-a716-657b4c98ff5d
-- title:
--   Grid samples coincide with the physical discrete Hermite tensor
-- statement:
--   Let $n,D\in\mathbb N$, $q\ge1$, and $a\in\{0,\ldots,D-1\}^n$. Put $M=2^q$, $\delta=\sqrt{4\pi/M}$, and $R=M\delta/2$. Let $\psi_a(x)=\prod_i\sqrt{\varphi(x_i)}H_{a_i}(x_i)/\sqrt{a_i!}$ be the tensor Hermite wavefunction. Sample it with cell-volume normalization, $v_a(j)=\delta^{n/2}\psi_a(-R+\delta j)$, and reindex each grid index by its most-significant-bit-first $q$-bit encoding. If $d_{q,k}$ denotes the public discrete Hermite ket, then
--
--   $$v_a(N(z_1),\ldots,N(z_n))=\prod_i d_{q,a_i}(z_i).$$
--
--   This exactly identifies the grid-vector normalization with the physical discrete Hermite tensor used on qubit registers.
-- source:
--   Original physical-grid identification for Krivcenko, Nguyen and de Wolf, https://arxiv.org/html/2609.40331v3, Section 5.1. Formalization: Solutions/Section5PhysicalHermiteGrid.lean, lines 77–96; the discrete Hermite normalization is specified in Definitions/Def_QuantumLTF_Example_HermiteModel.lean.

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_6b.hex_66.Def_QuantumLTF_Membership_Supplement_band1D53
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_0c.hex_22.Def_QuantumLTF_Membership_Supplement_bandWeight
import Definitions.hex_7c.hex_03.Def_QuantumLTF_Membership_Supplement_hermCoeff
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_f5.hex_66.Def_Section5Verified_Section5GridIsometry
import Definitions.hex_4f.hex_58.Def_Section5Verified_Section5HermiteFoundations
import Definitions.hex_64.hex_16.Def_Section5Verified_Section5HermiteWavefunctions
import Definitions.hex_96.hex_7f.Def_Section5Verified_Section5MultivariateSampling
import Definitions.hex_aa.hex_63.Def_Section5Verified_Section5PhysicalHermiteGrid
import Definitions.hex_b4.hex_47.Def_Section5Verified_Section5ProductSampling
import Mathlib
set_option autoImplicit false
open MeasureTheory QAlgorithms QuantumLTF.Example Aux_w_53_hermite

theorem section5_tensor_grid_vector_bits (n q D : ℕ) (hq : 0 < q) (a : Fin n → Fin D) :
    section5_grid_bit_isometry n q
      (section5_grid_vector n (2^q) (section5_tensor_family (section5_complex_wave D) n a)) =
      section5_discrete_hermite_tensor n q D a := by sorry
