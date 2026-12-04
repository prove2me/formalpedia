-- Prove2me | Theorems.hex_c6.hex_c8.Thm_GlobalTheory_dsig_eq_fdegHC_of_gap
-- name    : GlobalTheory.dsig_eq_fdegHC_of_gap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:28:20.094736+00:00
-- url     : https://prove2.me/theorems/c6c807c1-fd33-51f4-8389-4da56760b1a4
-- title:
--   Global Theory: dsig eq fdeg HC of gap
-- statement:
--   The Global Theory construction uses the dsig eq fdeg HC of gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FormalDegreeEqHarishChandraOfGap.lean#L11-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FormalDegreeEqHarishChandraOfGap.lean#L11-L35

import Mathlib
import Definitions.hex_00.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypFD
import Definitions.hex_80.hex_e1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FinalClosed
import Definitions.hex_d2.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_DegIUp
import Definitions.hex_14.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraFormalDegreeCompactDualLargeGapsStatement
import Definitions.hex_32.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormalDegreeEqHarishChandraOfGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open GlobalTheory

theorem GlobalTheory.dsig_eq_fdegHC_of_gap : ∀ (D : D7), Ties D → ∀ (τ : D.what₂.Tau) (h : ℝ),
    Formalism.QuantumDeterminants.IsHCParam (lamSH D.R (D.hc τ)) → Formalism.QuantumDeterminants.GapAtLeast (epsSH D.R) (lamSH D.R (D.hc τ)) h →
    Formalism.MainNotions.GapDS.thrE (epsSH D.R) + 1 < h → D.dsig τ = Formalism.QuantumDeterminants.fdegHC (lamSH D.R (D.hc τ)) := by sorry
