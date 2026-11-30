-- Prove2me | Theorems.hex_6c.hex_a1.Thm_QEC_Coding_TannerLiftedProduct_exists_pk22LPSFamily_of_ramanujanOperatorBound
-- name    : QEC.Coding.TannerLiftedProduct.exists_pk22LPSFamily_of_ramanujanOperatorBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T11:59:30.595541+00:00
-- url     : https://prove2.me/theorems/6ca1f900-39c1-4ebf-b630-369b1d8a462b
-- title:
--   Tanner Lifted Product: exists pk22 LPSFamily of ramanujan Operator Bound
-- statement:
--   Operator-norm form of the terminal LPS assembly.  This is the interface
--   produced directly by a representation-theoretic proof of the LPS theorem;
--   the finite self-adjoint spectral bridge above converts it to the bilinear
--   estimate used by graph mixing.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSGoodFamilyAssembly.lean#L385-L410
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSGoodFamilyAssembly.lean#L385-L410

import Definitions.hex_1d.hex_52.Def_QEC_Coding_ExpanderCodes_CompatibleLocalPair
import Definitions.hex_ea.hex_1e.Def_QEC_Coding_ExpanderCodes_LPSCodeFamily
import Definitions.hex_44.hex_ff.Def_QEC_Coding_ExpanderCodes_SmallSetExpansionSpectrum
import Definitions.hex_4e.hex_1a.Def_QEC_Coding_ExpanderCodes_LPSRamanujanTraceBridge
import Definitions.hex_a1.hex_8b.Def_QEC_Coding_ExpanderCodes_LPSGoodFamilyAssembly
import Theorems.hex_ef.hex_0d.Thm_QEC_Coding_TannerLiftedProduct_card_lpsQuaternionShell_eq_prime_add_one

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
attribute [local instance] QEC.Coding.TannerLiftedProduct.pk22LPSFamilyQubitDecidableEq

theorem QEC.Coding.TannerLiftedProduct.exists_pk22LPSFamily_of_ramanujanOperatorBound
    (F : Type) [Field F] [Fintype F]
    (targetRate : ℝ) (hRatePositive : 0 < targetRate)
    (hRate : targetRate < 1)
    (hRamanujan : ∀ (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) (n : ℕ),
      SmallSetExpansion.HasMeanZeroOperatorBound
        (rightCayleyGraph (lpsQuaternionFamilyLabel hp hp4 n))
        (2 * Real.sqrt (p : ℝ))) :
    ∃ (t : ℕ)
      (a : CompatibleDegreePrime (pk22LocalWidth (Nat.card F) t))
      (h h' : Matrix (PK22Check (Nat.card F) t a)
        (PK22Direction (Nat.card F) t a) F),
      let hCount := card_lpsQuaternionShell_eq_prime_add_one
        a.prime a.oneModFour
      QEC.QLDPC.IsAsymptoticallyGoodQLDPCFamily
          (lpsSemanticFamily a.prime a.oneModFour hCount h h') ∧
        QEC.QLDPC.HasEventualRateAtLeast
          (lpsSemanticFamily a.prime a.oneModFour hCount h h') targetRate := by sorry
