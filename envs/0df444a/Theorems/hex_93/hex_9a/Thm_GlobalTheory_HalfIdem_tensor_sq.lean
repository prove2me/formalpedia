-- Prove2me | Theorems.hex_93.hex_9a.Thm_GlobalTheory_HalfIdem_tensor_sq
-- name    : GlobalTheory.HalfIdem.tensor_sq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:56:42.263139+00:00
-- url     : https://prove2.me/theorems/939af96d-bc4e-5354-b5d0-64734031eee4
-- title:
--   Half Idem: tensor sq
-- statement:
--   The Half Idem construction uses the tensor sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitPlacesSelectingAdelicIdempotent.lean#L95-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitPlacesSelectingAdelicIdempotent.lean#L95-L99

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_2e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwo
import Definitions.hex_5e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlacesSelectingAdelicIdempotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.WeilParts
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HalfIdem
open GlobalTheory.SplitIdem

theorem GlobalTheory.HalfIdem.tensor_sq {F A E : Type} [Field F] [CommRing A] [Algebra F A] [Field E] [Algebra F E] (δ : E) (n : ℕ)
    (h : δ ^ 2 = -(n : E)) : ((1 : A) ⊗ₜ[F] δ) * ((1 : A) ⊗ₜ[F] δ) = -(n : A ⊗[F] E) := by sorry
