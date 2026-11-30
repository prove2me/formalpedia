-- Prove2me | Theorems.hex_9c.hex_9b.Thm_PI_UnitaryGroupMassFormula_LocDensCorank_cong_dens
-- name    : PI.UnitaryGroupMassFormula.LocDensCorank.cong_dens
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:57:32.003445+00:00
-- url     : https://prove2.me/theorems/9c9bc4a1-7728-55ce-8d99-dbc6b166cae8
-- title:
--   Loc Dens Corank: cong dens
-- statement:
--   The Loc Dens Corank construction uses the cong dens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalDensityCorank/CongruenceDensity.lean#L149-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalDensityCorank/CongruenceDensity.lean#L149-L197

import Mathlib
import Definitions.hex_24.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_SplitCount
import Definitions.hex_ef.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGFL
import Definitions.hex_2c.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_FlbHZeroRight
import Definitions.hex_49.hex_c2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_CongruenceDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LocDensCorank
open Formalism.MainNotions.S
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V]

theorem PI.UnitaryGroupMassFormula.LocDensCorank.cong_dens (H : Loc.HermSp M V) (ϖ : 𝒪[F]) (Λ : Submodule M.L.O V) {ι : Type} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι E) (hA : ∀ i j, A i j ∈ M.L.O)
    (hdet : ∃ y ∈ M.L.O, A.det * y = 1) (G : Matrix ι ι E) :
    H.dens ϖ Λ ((A.map M.L.cj).transpose * G * A) = H.dens ϖ Λ G := by sorry
