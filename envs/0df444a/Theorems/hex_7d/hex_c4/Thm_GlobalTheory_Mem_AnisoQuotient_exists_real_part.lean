-- Prove2me | Theorems.hex_7d.hex_c4.Thm_GlobalTheory_Mem_AnisoQuotient_exists_real_part
-- name    : GlobalTheory.Mem.AnisoQuotient.exists_real_part
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:13:23.541265+00:00
-- url     : https://prove2.me/theorems/7dc48297-5723-5774-a134-a9b1f0a0f3a3
-- title:
--   Aniso Quotient: exists real part
-- statement:
--   The Aniso Quotient construction uses the exists real part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBoundedUnitary.lean#L375-L399
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBoundedUnitary.lean#L375-L399

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_47.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteClassSetHermitianUnitaryOpenLevel
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundedUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.AnisoQuotient

theorem GlobalTheory.Mem.AnisoQuotient.exists_real_part (D : D7) (V : HSp D) (hV : IsAniso V) {θ : InfF D} (hθ : IsInfFam θ) :
    ∃ (R : ℝ) (𝓒 : Set (Matrix (Fin V.rank) (Fin V.rank) D.host.E)), 𝓒.Finite ∧ ∀ x : GA D V,
      ∃ u ∈ GQ V, ∃ B : Matrix (Fin V.rank) (Fin V.rank) D.host.E, ∃ M ∈ 𝓒, mt V u = (B * M).map (incA D) ∧
        (∀ a b, IsIntegral ℤ (B a b)) ∧ ∀ a b τ, ‖θ τ (infPart D ((mt V x * B.map (incA D)) a b))‖ ≤ R := by sorry
