-- Prove2me | Theorems.hex_67.hex_47.Thm_PI_SelfDualHermitianLattices_Hd_locE_exists_delta
-- name    : PI.SelfDualHermitianLattices.Hd.locE_exists_delta
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:49:53.827997+00:00
-- url     : https://prove2.me/theorems/6747274f-ea83-5612-bd87-2d49ad1df0b1
-- title:
--   Hd: loc E exists delta
-- statement:
--   The Hd construction uses the loc E exists delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HenselianStabilizerConjugacy/LocEExistsDelta.lean#L56-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HenselianStabilizerConjugacy/LocEExistsDelta.lean#L56-L102

import Definitions.hex_c4.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HenselianStabilizerConjugacy_IsSelfDual
import Definitions.hex_0d.hex_d9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HenselianStabilizerConjugacy_LocEExistsDelta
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
open scoped Classical
set_option linter.style.haveILetI false
open ValuativeRel
open PI PI.SelfDualHermitianLattices PI.SelfDualHermitianLattices.Hd
open Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]

theorem PI.SelfDualHermitianLattices.Hd.locE_exists_delta (L : LocE F E) [IsNonarchimedeanLocalField F] :
    ∃ δ : E, δ ∈ L.O ∧ δ ≠ 0 ∧ L.cj δ = -δ ∧ ∃ d : F, d ≠ 0 ∧ δ * δ = algebraMap F E d := by sorry
