-- Prove2me | Theorems.hex_c2.hex_ba.Thm_GlobalTheory_LagrInv_iso_span
-- name    : GlobalTheory.LagrInv.iso_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:44:02.537589+00:00
-- url     : https://prove2.me/theorems/c2babb74-afb6-5701-bc5b-a10add8886ee
-- title:
--   Lagr Inv: iso span
-- statement:
--   The Lagr Inv construction uses the iso span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerThetaLatticeTranslation.lean#L24-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerThetaLatticeTranslation.lean#L24-L41

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Definitions.hex_9b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerThetaLatticeTranslation
import Theorems.hex_8b.hex_1f.Thm_Formalism_MainNotions_PrimeDegreeVariant_FamilyFreeObjectInputs_toA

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
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.LagrInv
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.LagrInv.iso_span {κ : Type} [Fintype κ] (Λ : Submodule F ((κ → F) × (κ → F)))
    (hΛ : ∀ a ∈ Λ, ∀ b ∈ Λ, a.1 ⬝ᵥ b.2 = b.1 ⬝ᵥ a.2) :
    ∀ p ∈ Submodule.span (AF F) (toA '' (Λ : Set ((κ → F) × (κ → F)))),
    ∀ q ∈ Submodule.span (AF F) (toA '' (Λ : Set ((κ → F) × (κ → F)))), p.1 ⬝ᵥ q.2 = q.1 ⬝ᵥ p.2 := by sorry
