-- Prove2me | Theorems.hex_99.hex_6c.Thm_Formalism_BasicNotions_TH_cartan1
-- name    : Formalism.BasicNotions.TH.cartan1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:59:01.893779+00:00
-- url     : https://prove2.me/theorems/996c36b5-d06e-4993-b57d-dec5b75df8c2
-- title:
--   TH: cartan1
-- statement:
--   The TH construction uses the cartan1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataTheta.lean#L284-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataTheta.lean#L284-L288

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

theorem Formalism.BasicNotions.TH.cartan1 {p q r s : ℕ} (a : Ix p q) (α : Ln p q r s →₀ ℕ) :
    fockAct1 p q r s (Eab a a) (monomial α 1) =
      (∑ c, lineSign a c * (((α (a, c) : ℕ) : ℂ) + 1 / 2)) • monomial α 1 := by sorry
