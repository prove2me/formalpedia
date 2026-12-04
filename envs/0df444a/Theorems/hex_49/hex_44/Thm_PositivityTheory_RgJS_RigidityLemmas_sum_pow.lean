-- Prove2me | Theorems.hex_49.hex_44.Thm_PositivityTheory_RgJS_RigidityLemmas_sum_pow
-- name    : PositivityTheory.RgJS.RigidityLemmas.sum_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:03:12.045433+00:00
-- url     : https://prove2.me/theorems/49441083-5633-5256-a9ec-9ad99ecb0059
-- title:
--   Rigidity Lemmas: sum pow
-- statement:
--   The Rigidity Lemmas construction uses the sum pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/RigidityCriterion/JacquetShalikaRigidityOfBound.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/RigidityCriterion/JacquetShalikaRigidityOfBound.lean#L29-L32

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_cf.hex_c4.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_RigidityCriterion_JacquetShalikaRigidityOfBound
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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
open PositivityTheory.RgJS.RigidityLemmas
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem PositivityTheory.RgJS.RigidityLemmas.sum_pow {d : ℕ} (f : Fin d → ℂˣ) (c : ℂˣ) (k : ℕ) :
    (((Finset.univ.val.map f).map (· * c)).map fun z : ℂˣ => ((z : ℂ)) ^ k).sum = ∑ a, ((f a : ℂ) * (c : ℂ)) ^ k := by sorry
