-- Prove2me | Theorems.hex_4c.hex_33.Thm_GlobalTheory_DblWeilBox_exists_smul_of_intertwine
-- name    : GlobalTheory.DblWeilBox.exists_smul_of_intertwine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:57:46.565983+00:00
-- url     : https://prove2.me/theorems/4c331d4b-8562-5918-a6f4-ea9040709f52
-- title:
--   Dbl Weil Box: exists smul of intertwine
-- statement:
--   The Dbl Weil Box construction uses the exists smul of intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingPairLatticeMeasure.lean#L29-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingPairLatticeMeasure.lean#L29-L62

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_72.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxC
import Definitions.hex_ff.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSymplecticDoubledHermitian
import Definitions.hex_ed.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergInvariantAdmissibleFormEqMulDiagonalIn
import Definitions.hex_70.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryCharacterTrivialOfSiegel
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicWeilRepSchrodingerModelUnique
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_51.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewDeterminantNeZeroFirstSpace
import Definitions.hex_cb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUgReindex
import Definitions.hex_f6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairLatticeMeasure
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
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory.DblDatum
noncomputable section
open GlobalTheory GlobalTheory.DblWeilBox
open GlobalTheory.WeilSchrodinger.DblTarget
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.DblWeilBox.exists_smul_of_intertwine (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ) {κ κ₂ V : Type} [Fintype κ] [Fintype κ₂]
    (a : V → (κ ⊕ κ → AF F) × (κ ⊕ κ → AF F)) (b : V → (κ₂ → AF F) × (κ₂ → AF F))
    (hdiag : ∀ x y, ∃ u, a u = (Sum.elim x x, Sum.elim y (-y)) ∧ (b u).1 = 0) (hb : ∀ x, ∃ u, b u = (x, 0))
    (T T' : ((κ ⊕ κ → AF F) → ℂ) →ₗ[ℂ] ((κ₂ → AF F) → ℂ))
    (hT : LinearMap.proj 0 ∘ₗ T ∈ (adeleClass F).adm (κ ⊕ κ)) (hT' : LinearMap.proj 0 ∘ₗ T' ∈ (adeleClass F).adm (κ ⊕ κ))
    (hi : ∀ u, ∀ Ψ ∈ schA F (κ ⊕ κ), T (schr ψ (a u) Ψ) = schr ψ (b u) (T Ψ))
    (hi' : ∀ u, ∀ Ψ ∈ schA F (κ ⊕ κ), T' (schr ψ (a u) Ψ) = schr ψ (b u) (T' Ψ))
    {Ψ₀ : (κ ⊕ κ → AF F) → ℂ} (hΨ₀ : Ψ₀ ∈ schA F (κ ⊕ κ)) (h0 : T' Ψ₀ 0 ≠ 0) :
    ∃ c : ℂ, ∀ Ψ ∈ schA F (κ ⊕ κ), T Ψ = c • T' Ψ := by sorry
