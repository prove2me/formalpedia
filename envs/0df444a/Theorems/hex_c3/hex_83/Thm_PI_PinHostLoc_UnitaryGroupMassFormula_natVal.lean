-- Prove2me | Theorems.hex_c3.hex_83.Thm_PI_PinHostLoc_UnitaryGroupMassFormula_natVal
-- name    : PI.PinHostLoc.UnitaryGroupMassFormula.natVal
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:36:48.978827+00:00
-- url     : https://prove2.me/theorems/c3833b02-6867-4306-b6a4-eec45dec3ee0
-- title:
--   Unitary Group Mass Formula: nat Val
-- statement:
--   The Unitary Group Mass Formula construction uses the nat Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalResidueCharacter/ResCharEq.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalResidueCharacter/ResCharEq.lean#L48-L50

import Mathlib
import Definitions.hex_e9.hex_90.Def_Formalism_PeriodIntegrals_PinHostLoc
import Definitions.hex_7e.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalResidueCharacter_ResCharEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField ValuativeRel WithZero
open PI PI.PinHostLoc PI.PinHostLoc.UnitaryGroupMassFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)} (A : Formalism.MainNotions.S.Loc.LocAt F E sig p)

theorem PI.PinHostLoc.UnitaryGroupMassFormula.natVal (n : ℕ) : p.valuation F ((n : ℕ) : F) = p.intValuation ((n : ℕ) : 𝓞 F) := by sorry
