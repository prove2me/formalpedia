-- Prove2me | Theorems.hex_c3.hex_0a.Thm_UpperTheory_V_AlgebraTools_chartIdeal_localization_isPrime
-- name    : UpperTheory.V.AlgebraTools.chartIdeal_localization_isPrime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:01:40.57431+00:00
-- url     : https://prove2.me/theorems/c30ac813-0c7c-5c6c-8f72-1011eafa8f8c
-- title:
--   Algebra Tools: chart Ideal localization is Prime
-- statement:
--   The Algebra Tools construction uses the chart Ideal localization is Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaDetChartPrime.lean#L10-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaDetChartPrime.lean#L10-L41

import Mathlib
import Definitions.hex_39.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CotInd
import Definitions.hex_f8.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DetLocus
import Definitions.hex_0c.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetChartCot
import Definitions.hex_bc.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaPolyReg
import Definitions.hex_d0.hex_6c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCotQuot
import Definitions.hex_8d.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetChartPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.chartIdeal_localization_isPrime :
    ∀ (P : Type) [CommRing P] [IsRegularLocalRing P] (ι : Type) [Fintype ι] [DecidableEq ι] (z : Matrix ι ι P) (m : ι → P),
      CotInd P (Sum.elim (fun ij : ι × ι => z ij.1 ij.2) m) →
      ∀ (c : ι) (Q : Ideal (MvPolynomial ι P)) [Q.IsPrime],
      (maximalIdeal P).map (MvPolynomial.C : P →+* MvPolynomial ι P) ≤ Q →
      ((chartIdeal z m c).map (algebraMap _ (Localization.AtPrime Q))).IsPrime := by sorry
