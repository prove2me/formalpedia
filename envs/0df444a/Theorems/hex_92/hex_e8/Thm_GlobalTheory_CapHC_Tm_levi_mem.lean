-- Prove2me | Theorems.hex_92.hex_e8.Thm_GlobalTheory_CapHC_Tm_levi_mem
-- name    : GlobalTheory.CapHC.Tm_levi_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:02:49.295+00:00
-- url     : https://prove2.me/theorems/92e8b767-43c1-5cba-b3d1-874714dde63a
-- title:
--   Cap HC: Tm levi mem
-- statement:
--   The Cap HC construction uses the Tm levi mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CapelliDetBlockLeviCongrModUpperBlockIdeal.lean#L97-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CapelliDetBlockLeviCongrModUpperBlockIdeal.lean#L97-L104

import Mathlib
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetBlockLeviCongrModUpperBlockIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
noncomputable section
open GlobalTheory GlobalTheory.CapHC
open Formalism.REAL
variable {A : Type} [Ring A] [Algebra ℂ A]

theorem GlobalTheory.CapHC.Tm_levi_mem {r m : ℕ} {X : Fin (r + m) → Fin (r + m) → A} (hX : GlRel X) (w : ℂ) (s t : Fin m)
    {y : A} (hy : y ∈ upperSpan X) : Tm X w (Fin.natAdd r s) (Fin.natAdd r t) * y ∈ upperSpan X := by sorry
