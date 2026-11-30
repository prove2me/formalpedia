-- Prove2me | Theorems.hex_d3.hex_75.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_subst_Dinv_iterate
-- name    : Formalism.L2.Th1.C.JetSubstitutionLemmas.subst_Dinv_iterate
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T09:04:42.890653+00:00
-- url     : https://prove2.me/theorems/d3751b44-3c59-48c3-b2fe-8b293600f769
-- title:
--   Jet Substitution Lemmas: subst Dinv iterate
-- statement:
--   The Jet Substitution Lemmas construction uses the subst Dinv iterate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/SecondCoefficientNorms/BinomialSeriesCoefficients/IntPSDerivativeOfLG.lean#L67-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/SecondCoefficientNorms/BinomialSeriesCoefficients/IntPSDerivativeOfLG.lean#L67-L72

import Definitions.hex_d0.hex_1e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_JetExpShape
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_88.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_DegreeLeOfMemAntidiagonal
import Definitions.hex_2a.hex_7b.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_IntPSDerivativeOfLG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.C
open Formalism.L2.Th1.C.JetSubstitutionLemmas
variable {K : Type} [Field K]

theorem Formalism.L2.Th1.C.JetSubstitutionLemmas.subst_Dinv_iterate {l linv : PowerSeries K} (h : IsLogPair l linv) (g : PowerSeries K)
    (i : ℕ) : PowerSeries.subst linv ((Dinv l)^[i] g) =
      (PowerSeries.derivative K)^[i] (PowerSeries.subst linv g) := by sorry
