-- Prove2me | Theorems.hex_84.hex_5f.Thm_GlobalTheory_FinSchrIrred_exists_pair_ne_one
-- name    : GlobalTheory.FinSchrIrred.exists_pair_ne_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:38:27.297892+00:00
-- url     : https://prove2.me/theorems/845fe24e-80ec-505a-b9e2-73c3d3601d20
-- title:
--   Fin Schr Irred: exists pair ne one
-- statement:
--   The Fin Schr Irred construction uses the exists pair ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergFiniteAdelicIrreducible.lean#L118-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergFiniteAdelicIrreducible.lean#L118-L138

import Mathlib
import Definitions.hex_a0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisFin
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_c5.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergFiniteAdelicIrreducible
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

theorem GlobalTheory.FinSchrIrred.exists_pair_ne_one {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (ψ : AddChar (AF F) ℂ)
    (hnt : ∀ v : HeightOneSpectrum (𝓞 F), ∃ t : Fv F v, psiLoc ψ v t ≠ 1) {z : κ → Af F} (hz : z ≠ 0) :
    ∃ b : κ → Af F, ψ (finA F (z ⬝ᵥ b)) ≠ 1 := by sorry
