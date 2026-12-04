-- Prove2me | Theorems.hex_db.hex_5a.Thm_PI_UnitaryGroupMassFormula_IAT_exists_not_mem_valuation_div_le_one
-- name    : PI.UnitaryGroupMassFormula.IAT.exists_not_mem_valuation_div_le_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:31:52.863498+00:00
-- url     : https://prove2.me/theorems/db5aa52a-47e8-55de-834c-3f05bcf0523c
-- title:
--   IAT: exists not mem valuation div le one
-- statement:
--   The IAT construction uses the exists not mem valuation div le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/AwayCore.lean#L24-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/AwayCore.lean#L24-L40

import Definitions.hex_6c.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_UpLatLoc0Of
import Definitions.hex_b9.hex_c9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_AwayLoc
import Definitions.hex_4d.hex_ba.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_PClassE
import Definitions.hex_8b.hex_18.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_StabiliserOfLocalTransport
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_b5.hex_cb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_AwayCore
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem PI.UnitaryGroupMassFormula.IAT.exists_not_mem_valuation_div_le_one (v0 p : HeightOneSpectrum (𝓞 F)) (hne : v0 ≠ p) (N : ℤ) (hN : N ≠ 0) :
    ∃ s : 𝓞 F, s ∉ p.asIdeal ∧ v0.valuation F (algebraMap (𝓞 F) F s / (N : F)) ≤ 1 := by sorry
