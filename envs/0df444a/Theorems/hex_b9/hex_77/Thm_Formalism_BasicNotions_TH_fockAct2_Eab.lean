-- Prove2me | Theorems.hex_b9.hex_77.Thm_Formalism_BasicNotions_TH_fockAct2_Eab
-- name    : Formalism.BasicNotions.TH.fockAct2_Eab
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T17:38:15.008891+00:00
-- url     : https://prove2.me/theorems/b977dc1f-6711-4e9f-978f-eee8aa0e85d2
-- title:
--   TH: fock Act2 Eab
-- statement:
--   The TH construction uses the fock Act2 Eab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataTheta.lean#L242-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataTheta.lean#L242-L247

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

theorem Formalism.BasicNotions.TH.fockAct2_Eab {p q r s : ℕ} (c d : Ix r s) :
    fockAct2 p q r s (Eab c d) = ∑ a, omE (a, c) (a, d) := by sorry
