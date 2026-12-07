-- Prove2me | Theorems.hex_66.hex_89.Thm_GlobalTheory_SchrCyclic_exists_periodic
-- name    : GlobalTheory.SchrCyclic.exists_periodic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:55:37.313289+00:00
-- url     : https://prove2.me/theorems/6689779d-cd54-593e-805f-3809638de56e
-- title:
--   Schr Cyclic: exists periodic
-- statement:
--   The Schr Cyclic construction uses the exists periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalSpanTranslatesOfNonzeroSchwartz.lean#L90-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalSpanTranslatesOfNonzeroSchwartz.lean#L90-L125

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
import Definitions.hex_81.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSpanTranslatesOfNonzeroSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SchrCyclic
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.SchrCyclic.exists_periodic {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    (hB : ∀ N ∈ 𝓝 (0 : V), ∃ W : AddSubgroup V, IsOpen (W : Set V) ∧ (W : Set V) ⊆ N)
    {φ : V → ℂ} (hφ : IsLocallyConstant φ) (hc : HasCompactSupport φ) :
    ∃ N ∈ 𝓝 (0 : V), ∀ W : AddSubgroup V, (W : Set V) ⊆ N → ∀ x, ∀ w ∈ W, φ (x + w) = φ x := by sorry
