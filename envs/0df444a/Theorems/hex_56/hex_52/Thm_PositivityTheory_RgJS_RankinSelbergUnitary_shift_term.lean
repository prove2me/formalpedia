-- Prove2me | Theorems.hex_56.hex_52.Thm_PositivityTheory_RgJS_RankinSelbergUnitary_shift_term
-- name    : PositivityTheory.RgJS.RankinSelbergUnitary.shift_term
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:03:16.809134+00:00
-- url     : https://prove2.me/theorems/565202dc-1688-56ce-b374-847b05cf0460
-- title:
--   Rankin Selberg Unitary: shift term
-- statement:
--   The Rankin Selberg Unitary construction uses the shift term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/ConjugateAnalyticity/RankinSelbergUnitaryOfPole.lean#L33-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/ConjugateAnalyticity/RankinSelbergUnitaryOfPole.lean#L33-L45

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

theorem PositivityTheory.RgJS.RankinSelbergUnitary.shift_term (N : ℕ) (hN : (N : ℂ) ≠ 0) (a b : ℂ) (σ τ τ' : ℝ) :
    a * (N : ℂ) ^ ((τ : ℂ) * Complex.I) * conj (b * (N : ℂ) ^ ((τ' : ℂ) * Complex.I)) *
        (N : ℂ) ^ (-((σ : ℂ) + ((τ - τ' : ℝ) : ℂ) * Complex.I)) = a * conj b * (N : ℂ) ^ (-(σ : ℂ)) := by sorry
