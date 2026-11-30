-- Prove2me | Theorems.hex_7e.hex_a7.Thm_PI_SelfDualHermitianLattices_Hd_QBasis_disc_unit
-- name    : PI.SelfDualHermitianLattices.Hd.QBasis.disc_unit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:51:29.740532+00:00
-- url     : https://prove2.me/theorems/7ea7dca6-1f48-5690-9169-867642c90665
-- title:
--   QBasis: disc unit
-- statement:
--   The QBasis construction uses the disc unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HenselianStabilizerConjugacy/LocEExistsDelta.lean#L282-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HenselianStabilizerConjugacy/LocEExistsDelta.lean#L282-L329

import Definitions.hex_c4.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HenselianStabilizerConjugacy_IsSelfDual
import Definitions.hex_0d.hex_d9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HenselianStabilizerConjugacy_LocEExistsDelta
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
open ValuativeRel
open PI PI.SelfDualHermitianLattices PI.SelfDualHermitianLattices.Hd
open Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable (L : LocE F E) [IsNonarchimedeanLocalField F]

theorem PI.SelfDualHermitianLattices.Hd.QBasis.disc_unit {L : LocE F E} (Q : QBasis L) : IsUnit (Q.t * Q.t - 4 * Q.n) := by sorry
