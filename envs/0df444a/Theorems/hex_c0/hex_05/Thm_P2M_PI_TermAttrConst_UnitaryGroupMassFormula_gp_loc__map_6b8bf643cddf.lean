-- Prove2me | Theorems.hex_c0.hex_05.Thm_P2M_PI_TermAttrConst_UnitaryGroupMassFormula_gp_loc__map_6b8bf643cddf
-- name    : P2M_PI_TermAttrConst_UnitaryGroupMassFormula_gp_loc__map_6b8bf643cddf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:20:42.157072+00:00
-- url     : https://prove2.me/theorems/c005c35a-57bd-58ea-bd9f-3b437cb9ab1e
-- title:
--   P2 M PI Term Attr Const Unitary Group Mass Formula gp loc  map 6b8bf643cddf: P2 M PI Term Attr Const Unitary Group Mass Formula gp loc  map 6b8bf643cddf
-- statement:
--   The P2 M PI Term Attr Const Unitary Group Mass Formula gp loc  map 6b8bf643cddf construction uses the P2 M PI Term Attr Const Unitary Group Mass Formula gp loc  map 6b8bf643cddf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/GpMfixMapLoc.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/GpMfixMapLoc.lean#L37-L40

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

theorem P2M_PI_TermAttrConst_UnitaryGroupMassFormula_gp_loc__map_6b8bf643cddf (p : Ideal (𝓞 E)) [p.IsPrime] {n : S.V ≃ₗ[E] S.V} (hn : IsAutLam S Λ n) {v : S.V}
    (hv : v ∈ Formalism.HermitianLatticesTheory.localization₂ p Λ) : n v ∈ Formalism.HermitianLatticesTheory.localization₂ p Λ := by sorry

alias «PI».«TermAttrConst».«UnitaryGroupMassFormula».«gp_locΛ_map» := P2M_PI_TermAttrConst_UnitaryGroupMassFormula_gp_loc__map_6b8bf643cddf
