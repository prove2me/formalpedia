-- Prove2me | Theorems.hex_db.hex_53.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_of_smul
-- name    : PI.TermAttrConst.UnitaryGroupMassFormula.gp_of_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:55:05.101521+00:00
-- url     : https://prove2.me/theorems/db536fd6-7892-51a8-967e-e7f2929fd98a
-- title:
--   Unitary Group Mass Formula: gp of smul
-- statement:
--   The Unitary Group Mass Formula construction uses the gp of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/GpLocPSubE.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/GpLocPSubE.lean#L54-L56

import Mathlib
import Definitions.hex_4e.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LocPBLatTransport
import Definitions.hex_1d.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpLocPSubE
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
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (p : Ideal (𝓞 E)) [p.IsPrime]

theorem PI.TermAttrConst.UnitaryGroupMassFormula.gp_of_smul {L : Submodule (𝓞 E) S.V} {s : 𝓞 E} (hs : s ∈ p.primeCompl) {v : S.V}
    (h : s • v ∈ Formalism.HermitianLatticesTheory.localization₂ p L) : v ∈ Formalism.HermitianLatticesTheory.localization₂ p L := by sorry
