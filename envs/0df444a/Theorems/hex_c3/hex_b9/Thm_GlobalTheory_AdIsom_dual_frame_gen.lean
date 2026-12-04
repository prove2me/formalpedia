-- Prove2me | Theorems.hex_c3.hex_b9.Thm_GlobalTheory_AdIsom_dual_frame_gen
-- name    : GlobalTheory.AdIsom.dual_frame_gen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:32:17.68595+00:00
-- url     : https://prove2.me/theorems/c3b9d611-e809-54ab-b24b-9472e2fefbfe
-- title:
--   Ad Isom: dual frame gen
-- statement:
--   The Ad Isom construction uses the dual frame gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemHatIffOfSelfDual.lean#L399-L426
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemHatIffOfSelfDual.lean#L399-L426

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Definitions.hex_3a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HalfPrincipalAndSplit
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links
open Formalism.IndefR.Datum (IsSelfDualC)
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP cO)
open GlobalTheory.NormSum.AdLattice (lat)
variable {D : D7}
variable (V : HSp D)
variable {V}

theorem GlobalTheory.AdIsom.dual_frame_gen {A : Type} [CommRing A] (S : Subring A) (σ : A →+* A) (hσ : ∀ a ∈ S, σ a ∈ S) {n : ℕ}
    {J : Matrix (Fin n) (Fin n) A} {β β' : GL (Fin n) A} (h : Formalism.UG.cT σ β.val * J * β'.val = 1) (y : Fin n → A) :
    (∀ x, (∀ i, ((β⁻¹).val *ᵥ x) i ∈ S) → Formalism.UG.hform σ J x y ∈ S) ↔ ∀ i, ((β'⁻¹).val *ᵥ y) i ∈ S := by sorry
