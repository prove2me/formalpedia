-- Prove2me | Theorems.hex_9d.hex_7f.Thm_Formalism_BasicNotions_TH_omE_diag
-- name    : Formalism.BasicNotions.TH.omE_diag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:53:08.254876+00:00
-- url     : https://prove2.me/theorems/9d7fa3e4-8dcc-5d91-987b-16c4e6315122
-- title:
--   TH: om E diag
-- statement:
--   The TH construction uses the om E diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataTheta.lean#L275-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataTheta.lean#L275-L282

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_46.hex_e5.Def_Formalism_FormalDegreeBessel_StatementG
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.TH
open Matrix MeasureTheory
attribute [instance] GKMod.acg GKMod.mod
attribute [instance] GrpData.grp GrpData.top GrpData.tgrp GrpData.ms GrpData.bs GrpData.isHaar
attribute [instance] URep.nacg URep.ips URep.cs
open MvPolynomial

theorem Formalism.BasicNotions.TH.omE_diag {p q r s : ℕ} (a : Ix p q) (c : Ix r s) (α : Ln p q r s →₀ ℕ) :
    omE (a, c) (a, c) (monomial α 1) =
      (lineSign a c * (((α (a, c) : ℕ) : ℂ) + 1 / 2)) • monomial α 1 := by sorry
