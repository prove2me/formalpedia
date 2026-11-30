-- Prove2me | Theorems.hex_6a.hex_d7.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_XLam_le
-- name    : PI.TermAttrConst.UnitaryGroupMassFormula.gp_XLam_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:27:32.077874+00:00
-- url     : https://prove2.me/theorems/6ad75e2b-b348-55e6-a1e1-3a0790c65ca6
-- title:
--   Unitary Group Mass Formula: gp XLam le
-- statement:
--   The Unitary Group Mass Formula construction uses the gp XLam le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/GpMfixMapLoc.lean#L89-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/GpMfixMapLoc.lean#L89-L102

import Mathlib
import Definitions.hex_ba.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpMfixLeU
import Definitions.hex_2e.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpMfixMapLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
set_option linter.style.haveILetI false
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
  IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
  {Λ : Submodule (𝓞 E) S.V}

theorem PI.TermAttrConst.UnitaryGroupMassFormula.gp_XLam_le (P : HeightOneSpectrum (𝓞 E)) (g : ℕ) {F' : LFlag S r T'} (hc : IsFixedConv Λ g F')
    (hP : (g : 𝓞 E) ∈ P.asIdeal) (K : Submodule (𝓞 E) S.V)
    (hK : ∀ s ∈ P.asIdeal.primeCompl, ∀ k : S.V, s • k ∈ K → k ∈ K) (he : ∀ a, F'.fl.e a ∈ K) :
    (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (XLam Λ F') ≤ K) := by sorry
