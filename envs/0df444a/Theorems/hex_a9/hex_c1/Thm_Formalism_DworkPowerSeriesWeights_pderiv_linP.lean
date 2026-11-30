-- Prove2me | Theorems.hex_a9.hex_c1.Thm_Formalism_DworkPowerSeriesWeights_pderiv_linP
-- name    : Formalism.DworkPowerSeriesWeights.pderiv_linP
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:59:34.813009+00:00
-- url     : https://prove2.me/theorems/a9c11651-4fbd-48b2-a37a-3f7b3561f626
-- title:
--   Dwork Power Series Weights: pderiv lin P
-- statement:
--   The Dwork Power Series Weights construction uses the pderiv lin P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/GaussJetProofs/ConstantCoeffAevalLinP.lean#L133-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/GaussJetProofs/ConstantCoeffAevalLinP.lean#L133-L136

import Definitions.hex_67.hex_f2.Def_Formalism_GaussJetBounds_StatementJ
import Definitions.hex_34.hex_ae.Def_Formalism_GaussJetBounds_GaussJetProofs_ThmAOp
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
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
universe u
open Formalism Formalism.DworkPowerSeriesWeights
open Formalism.IncomingBounds
variable {K : Type u} [Field K] {ι ι' : Type} [Fintype ι] [Fintype ι']

theorem Formalism.DworkPowerSeriesWeights.pderiv_linP (A : ι → ι' → K) (i : ι) (j : ι') :
    MvPolynomial.pderiv i (linP A j) = MvPolynomial.C (A i j) := by sorry
