-- Prove2me | Theorems.hex_7c.hex_0b.Thm_GlobalTheory_LFun_isSatVecGL_of_isSpherical
-- name    : GlobalTheory.LFun.isSatVecGL_of_isSpherical
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T10:00:43.60435+00:00
-- url     : https://prove2.me/theorems/7c0b0d89-2e3a-4cae-9585-a93a25b63bec
-- title:
--   LFun: is Sat Vec GL of is Spherical
-- statement:
--   The LFun construction uses the is Sat Vec GL of is Spherical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsSatVecUOfIsSphericalU.lean#L175-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsSatVecUOfIsSphericalU.lean#L175-L183

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Definitions.hex_82.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinsumDosetIndSmul
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.PRep
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) {n : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {w}
variable {ρ : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V} {x : V} {B B' : Multiset ℂˣ}

theorem GlobalTheory.LFun.isSatVecGL_of_isSpherical {α : Fin n → ℂˣ} {φ : GL (Fin n) (w.adicCompletion E) → ℂ}
    (h : Formalism.UG.IsSpherical E w (fun i => (α i : ℂ)) φ) (h0 : φ ≠ 0) :
    IsSatVecGL w (rightReg ℂ _ ℂ) φ (Finset.univ.val.map α) := by sorry
