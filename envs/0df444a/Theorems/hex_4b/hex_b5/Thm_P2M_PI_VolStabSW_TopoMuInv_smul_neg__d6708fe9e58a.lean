-- Prove2me | Theorems.hex_4b.hex_b5.Thm_P2M_PI_VolStabSW_TopoMuInv_smul_neg__d6708fe9e58a
-- name    : P2M_PI_VolStabSW_TopoMuInv_smul_neg__d6708fe9e58a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:57:16.035815+00:00
-- url     : https://prove2.me/theorems/4bb50cb8-c003-4a06-85af-483572b3a364
-- title:
--   P2 M PI Vol Stab SW Topo Mu Inv smul neg  d6708fe9e58a: P2 M PI Vol Stab SW Topo Mu Inv smul neg  d6708fe9e58a
-- statement:
--   The P2 M PI Vol Stab SW Topo Mu Inv smul neg  d6708fe9e58a construction uses the P2 M PI Vol Stab SW Topo Mu Inv smul neg  d6708fe9e58a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/TopoMuInv.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/TopoMuInv.lean#L45-L49

import Mathlib
import Definitions.hex_b8.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoFibInv
import Definitions.hex_db.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoMuInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW PI.VolStabSW.TopoMuInv
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix NumberField IsDedekindDomain
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
  (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
  [SecondCountableTopology R] (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)

theorem P2M_PI_VolStabSW_TopoMuInv_smul_neg__d6708fe9e58a (h : HA R σ J) {n : ℕ} (X : Fin n → Fin M → R ⊗[F] E) :
    h • (-X) = -(h • X) := by sorry

alias «PI».«VolStabSW».«TopoMuInv».«smul_neg'» := P2M_PI_VolStabSW_TopoMuInv_smul_neg__d6708fe9e58a
