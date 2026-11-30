-- Prove2me | Theorems.hex_83.hex_9a.Thm_Formalism_BasicNotions_TH_X_mul_pderiv_monomial
-- name    : Formalism.BasicNotions.TH.X_mul_pderiv_monomial
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:58:25.533288+00:00
-- url     : https://prove2.me/theorems/839ab37f-32fb-4c68-833f-70e87796552a
-- title:
--   TH: X mul pderiv monomial
-- statement:
--   The TH construction uses the X mul pderiv monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataTheta.lean#L249-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataTheta.lean#L249-L260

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

theorem Formalism.BasicNotions.TH.X_mul_pderiv_monomial {σ : Type*} [DecidableEq σ] (l : σ) (α : σ →₀ ℕ) :
    (X l : MvPolynomial σ ℂ) * pderiv l (monomial α 1) = ((α l : ℕ) : ℂ) • monomial α 1 := by sorry
