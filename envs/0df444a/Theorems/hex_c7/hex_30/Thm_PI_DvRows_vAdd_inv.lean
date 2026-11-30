-- Prove2me | Theorems.hex_c7.hex_30.Thm_PI_DvRows_vAdd_inv
-- name    : PI.DvRows.vAdd_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T05:29:35.348809+00:00
-- url     : https://prove2.me/theorems/c7305773-8e5e-4022-a077-b8ea5158f2dc
-- title:
--   Dv Rows: v Add inv
-- statement:
--   The Dv Rows construction uses the v Add inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ProjectionRows/Pairing.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ProjectionRows/Pairing.lean#L36-L38

import Mathlib
import Definitions.hex_4c.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionRows_LatticeFinitelyGenerated
import Definitions.hex_d3.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionRows_LocFree
import Definitions.hex_36.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionRows_Adapted
import Definitions.hex_ab.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionRows_Pairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.DvRows
open NumberField IsDedekindDomain Formalism.BasicNotions PI.Dv Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K]

theorem PI.DvRows.vAdd_inv (w : HeightOneSpectrum (𝓞 K)) (x : K) : vAdd w x⁻¹ = -vAdd w x := by sorry
