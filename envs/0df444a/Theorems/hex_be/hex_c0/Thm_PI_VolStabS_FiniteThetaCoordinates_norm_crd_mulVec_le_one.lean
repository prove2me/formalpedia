-- Prove2me | Theorems.hex_be.hex_c0.Thm_PI_VolStabS_FiniteThetaCoordinates_norm_crd_mulVec_le_one
-- name    : PI.VolStabS.FiniteThetaCoordinates.norm_crd_mulVec_le_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:02:58.974609+00:00
-- url     : https://prove2.me/theorems/bec07e41-2d52-49d8-9478-4e723e764bcd
-- title:
--   Finite Theta Coordinates: norm crd mul Vec le one
-- statement:
--   The Finite Theta Coordinates construction uses the norm crd mul Vec le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/FinTheta.lean#L92-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/FinTheta.lean#L92-L104

import Mathlib
import Definitions.hex_7a.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_VolStabFromSWS
import Definitions.hex_37.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FinTheta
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
open PI PI.VolStabS PI.VolStabS.FiniteThetaCoordinates
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E] {d : ℕ} (b : Module.Basis (Fin d) F E)

theorem PI.VolStabS.FiniteThetaCoordinates.norm_crd_mulVec_le_one {R K : Type} [CommRing R] [Algebra F R] [NormedField K]
    [IsUltrametricDist K] (φ : R →+* K)
    {M : ℕ} (m : Matrix (Fin M) (Fin M) (R ⊗[F] E)) (y : Fin M → R ⊗[F] E)
    (hA : ∀ i j p, ‖φ (crd b R (m i j) p)‖ ≤ 1) (hB : ∀ j q, ‖φ (crd b R (y j) q)‖ ≤ 1)
    (hC : ∀ p q k, ‖φ (algebraMap F R (b.repr (b p * b q) k))‖ ≤ 1) (i : Fin M) (k : Fin d) :
    ‖φ (crd b R ((m.mulVec y) i) k)‖ ≤ 1 := by sorry
