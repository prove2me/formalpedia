-- Prove2me | Theorems.hex_58.hex_8d.Thm_GlobalTheory_FinSchrIrred_exists_eqOn
-- name    : GlobalTheory.FinSchrIrred.exists_eqOn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:36:39.858497+00:00
-- url     : https://prove2.me/theorems/588dc8db-f580-5315-89eb-9779c47dba31
-- title:
--   Fin Schr Irred: exists eq On
-- statement:
--   The Fin Schr Irred construction uses the exists eq On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergFiniteAdelicIrreducible.lean#L46-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergFiniteAdelicIrreducible.lean#L46-L70

import Mathlib
import Definitions.hex_a0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisFin
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_c5.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergFiniteAdelicIrreducible
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.FinHeis Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.FinSchrIrred
variable {X : Type} [TopologicalSpace X]
variable (A : Subalgebra ℂ (X → ℂ)) (hA : ∀ f ∈ A, IsLocallyConstant f)
  (hsep : ∀ x y : X, x ≠ y → ∃ f ∈ A, f x ≠ f y)
include hA hsep

theorem GlobalTheory.FinSchrIrred.exists_eqOn {φ : X → ℂ} (hφ : IsLocallyConstant φ) {K : Set X} (hK : IsCompact K) :
    ∃ f ∈ A, ∀ y ∈ K, f y = φ y := by sorry
