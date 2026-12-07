-- Prove2me | Theorems.hex_ad.hex_b5.Thm_GlobalTheory_HeisFinFin_finS_eventually_eq
-- name    : GlobalTheory.HeisFinFin.finS_eventually_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:59:21.050405+00:00
-- url     : https://prove2.me/theorems/adb5a446-b084-57a0-aa74-95faf8d00a79
-- title:
--   Heis Fin Fin: fin S eventually eq
-- statement:
--   The Heis Fin Fin construction uses the fin S eventually eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergSchwartzFiniteValues.lean#L17-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergSchwartzFiniteValues.lean#L17-L58

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_a7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatInvariantUnderIntegralLattice
import Definitions.hex_7d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSchwartzFiniteValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.HeisFinFin
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.HeisFinFin.finS_eventually_eq (ψ : AddChar (AF F) ℂ) (hψ : Continuous ψ) {g : (κ → Af F) → ℂ}
    (hg : g ∈ SB (κ → Af F)) (w₀ : (κ → Af F) × (κ → Af F) × Af F) :
    ∀ᶠ w in 𝓝 w₀, GlobalTheory.HeisSchA.finS ψ g w.1 w.2.1 w.2.2 = GlobalTheory.HeisSchA.finS ψ g w₀.1 w₀.2.1 w₀.2.2 := by sorry
