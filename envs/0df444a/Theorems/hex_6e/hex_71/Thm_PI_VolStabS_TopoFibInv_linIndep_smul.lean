-- Prove2me | Theorems.hex_6e.hex_71.Thm_PI_VolStabS_TopoFibInv_linIndep_smul
-- name    : PI.VolStabS.TopoFibInv.linIndep_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:59:07.883437+00:00
-- url     : https://prove2.me/theorems/6e713cfa-2e61-5cdf-a783-49173afa9685
-- title:
--   Topo Fib Inv: lin Indep smul
-- statement:
--   The Topo Fib Inv construction uses the lin Indep smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/TopoFibInv.lean#L91-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/TopoFibInv.lean#L91-L93

import Mathlib
import Definitions.hex_93.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_PullLocSt
import Definitions.hex_c8.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoGram
import Definitions.hex_8f.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RestrProd
import Definitions.hex_5b.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoFibInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS PI.VolStabS.TopoFibInv
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
  (σ : E →ₐ[F] E) {M a : ℕ} (J : Matrix (Fin M) (Fin M) E)

theorem PI.VolStabS.TopoFibInv.linIndep_smul (h : HA R σ J) (X : Fin a → Fin M → R ⊗[F] E) :
    LinearIndependent (R ⊗[F] E) (h • X) ↔ LinearIndependent (R ⊗[F] E) X := by sorry
