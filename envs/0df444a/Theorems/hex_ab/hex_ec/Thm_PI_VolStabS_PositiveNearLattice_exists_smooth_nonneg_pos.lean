-- Prove2me | Theorems.hex_ab.hex_ec.Thm_PI_VolStabS_PositiveNearLattice_exists_smooth_nonneg_pos
-- name    : PI.VolStabS.PositiveNearLattice.exists_smooth_nonneg_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:58:54.074973+00:00
-- url     : https://prove2.me/theorems/abec682f-d8f0-5590-8f7a-aad37dd834a3
-- title:
--   Positive Near Lattice: exists smooth nonneg pos
-- statement:
--   The Positive Near Lattice construction uses the exists smooth nonneg pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/PosNear.lean#L169-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/PosNear.lean#L169-L185

import Mathlib
import Definitions.hex_7a.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_VolStabFromSWS
import Definitions.hex_5b.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfAll
import Definitions.hex_1f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_T2SpaceTensorProductFiniteExtension
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_b5.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_PosNear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open PI.VolStabS.PositiveNearLattice
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
variable [FiniteDimensional F E] {d : ℕ} (b : Module.Basis (Fin d) F E)

theorem PI.VolStabS.PositiveNearLattice.exists_smooth_nonneg_pos {a M N : ℕ} (e0 : (Fin a → Fin M → Ainf F ⊗[F] E) ≃ₜ (Fin N → ℝ))
    (he0 : ∀ x y, e0 (x + y) = e0 x + e0 y) (x0 : Fin a → Fin M → Ainf F ⊗[F] E) :
    ∃ fi : (Fin a → Fin M → Ainf F ⊗[F] E) → ℝ, Continuous fi ∧ HasCompactSupport fi ∧
      (∀ y, 0 ≤ fi y) ∧ fi x0 ≠ 0 ∧ Formalism.L2.SG.Pf.NcWeil.IsSmoothCc F E (fun Y => (fi Y : ℂ)) := by sorry
