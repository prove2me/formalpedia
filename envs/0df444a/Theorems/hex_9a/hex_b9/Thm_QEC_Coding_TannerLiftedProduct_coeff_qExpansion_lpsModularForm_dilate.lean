-- Prove2me | Theorems.hex_9a.hex_b9.Thm_QEC_Coding_TannerLiftedProduct_coeff_qExpansion_lpsModularForm_dilate
-- name    : QEC.Coding.TannerLiftedProduct.coeff_qExpansion_lpsModularForm_dilate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T22:14:39.068061+00:00
-- url     : https://prove2.me/theorems/9ab9ea8b-722e-4c3b-9917-0f72d74cddbc
-- title:
--   Tanner Lifted Product: coeff q Expansion lps Modular Form dilate
-- statement:
--   The Tanner Lifted Product construction uses the coeff q Expansion lps Modular Form dilate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSModularDilation.lean#L192-L200
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSModularDilation.lean#L192-L200

import Definitions.hex_1c.hex_1b.Def_QEC_Coding_ExpanderCodes_LPSIteratedEisenstein
import Definitions.hex_ca.hex_4b.Def_QEC_Coding_ExpanderCodes_LPSEisensteinDifference
import Definitions.hex_dc.hex_31.Def_QEC_Coding_ExpanderCodes_LPSModularDilation
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex Filter Topology
open scoped UpperHalfPlane ModularForm MatrixGroups Manifold

theorem QEC.Coding.TannerLiftedProduct.coeff_qExpansion_lpsModularForm_dilate (N m : ℕ) [NeZero N] (hm : 0 < m)
    (f : ModularForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) (n : ℕ) :
    PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (lpsModularForm_dilate N m hm f))=
      lpsModularDilationCoefficient
        (fun k => PowerSeries.coeff k (UpperHalfPlane.qExpansion 1 f)) m n := by sorry
