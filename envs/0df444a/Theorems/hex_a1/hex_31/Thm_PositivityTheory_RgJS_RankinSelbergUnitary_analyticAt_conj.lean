-- Prove2me | Theorems.hex_a1.hex_31.Thm_PositivityTheory_RgJS_RankinSelbergUnitary_analyticAt_conj
-- name    : PositivityTheory.RgJS.RankinSelbergUnitary.analyticAt_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:02:45.561705+00:00
-- url     : https://prove2.me/theorems/a1319b1a-0a15-55eb-864e-315c29693e23
-- title:
--   Rankin Selberg Unitary: analytic At conj
-- statement:
--   The Rankin Selberg Unitary construction uses the analytic At conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/ConjugateAnalyticity/RankinSelbergUnitaryOfPole.lean#L149-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/ConjugateAnalyticity/RankinSelbergUnitaryOfPole.lean#L149-L157

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_a2.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_ConjugateAnalyticity_RankinSelbergUnitaryOfPole
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.RankinSelbergUnitary

theorem PositivityTheory.RgJS.RankinSelbergUnitary.analyticAt_conj {G : ℂ → ℂ} {σ : ℝ} (h : AnalyticAt ℂ G σ) :
    AnalyticAt ℂ (fun s => conj (G (conj s))) σ := by sorry
