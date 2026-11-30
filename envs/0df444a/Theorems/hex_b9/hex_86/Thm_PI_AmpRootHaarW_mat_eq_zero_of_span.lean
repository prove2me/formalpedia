-- Prove2me | Theorems.hex_b9.hex_86.Thm_PI_AmpRootHaarW_mat_eq_zero_of_span
-- name    : PI.AmpRootHaarW.mat_eq_zero_of_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:58:16.793375+00:00
-- url     : https://prove2.me/theorems/b986c23c-eafb-4c3e-92c6-bb619931d572
-- title:
--   Amp Root Haar W: mat eq zero of span
-- statement:
--   The Amp Root Haar W construction uses the mat eq zero of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/MatEqZeroOfSpan.lean#L222-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/MatEqZeroOfSpan.lean#L222-L239

import Definitions.hex_a4.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_NegOnePowMulSelf
import Definitions.hex_f2.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_ContinuousRootCoords
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
import Definitions.hex_b7.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_MatEqZeroOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.AmpRootHaarW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon PI.AmpRootJacW
variable {k r : ℕ}

theorem PI.AmpRootHaarW.mat_eq_zero_of_span {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
    (V : Matrix (Fin m) ι ℂ) (hdet : IsUnit (Vᴴ * (H * V)).det) (d : Matrix (Fin m) (Fin m) ℂ)
    (h1 : d * V = 0) (h2 : ∀ v, Vᴴ *ᵥ (H *ᵥ v) = 0 → d *ᵥ v = 0) : d = 0 := by sorry
