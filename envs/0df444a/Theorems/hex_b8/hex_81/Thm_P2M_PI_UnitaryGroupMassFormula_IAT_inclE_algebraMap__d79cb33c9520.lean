-- Prove2me | Theorems.hex_b8.hex_81.Thm_P2M_PI_UnitaryGroupMassFormula_IAT_inclE_algebraMap__d79cb33c9520
-- name    : P2M_PI_UnitaryGroupMassFormula_IAT_inclE_algebraMap__d79cb33c9520
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:32:09.335485+00:00
-- url     : https://prove2.me/theorems/b881c849-c565-53dc-bd2d-1ed7deddd1bf
-- title:
--   P2 M PI Unitary Group Mass Formula IAT incl E algebra Map  d79cb33c9520: P2 M PI Unitary Group Mass Formula IAT incl E algebra Map  d79cb33c9520
-- statement:
--   The P2 M PI Unitary Group Mass Formula IAT incl E algebra Map  d79cb33c9520 construction uses the P2 M PI Unitary Group Mass Formula IAT incl E algebra Map  d79cb33c9520 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/AwayCore.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/AwayCore.lean#L19-L22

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

theorem P2M_PI_UnitaryGroupMassFormula_IAT_inclE_algebraMap__d79cb33c9520 (R : Type) [CommRing R] [Algebra F R] (f : F) :
    inclE (F := F) R (algebraMap F E f) = (1 : E) ⊗ₜ[F] (algebraMap F R f) := by sorry

alias «PI».«UnitaryGroupMassFormula».«IAT».«inclE_algebraMap'» := P2M_PI_UnitaryGroupMassFormula_IAT_inclE_algebraMap__d79cb33c9520
