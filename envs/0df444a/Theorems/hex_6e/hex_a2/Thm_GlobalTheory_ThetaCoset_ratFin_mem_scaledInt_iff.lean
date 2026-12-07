-- Prove2me | Theorems.hex_6e.hex_a2.Thm_GlobalTheory_ThetaCoset_ratFin_mem_scaledInt_iff
-- name    : GlobalTheory.ThetaCoset.ratFin_mem_scaledInt_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:05:10.656951+00:00
-- url     : https://prove2.me/theorems/6ea206b3-2f4f-5efd-9089-44e2e058ac09
-- title:
--   Theta Coset: rat Fin mem scaled Int iff
-- statement:
--   The Theta Coset construction uses the rat Fin mem scaled Int iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSumCosetLattice.lean#L21-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSumCosetLattice.lean#L21-L46

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_66.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTracePairingBilinearNondegenerate
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_01.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiFinRat
import Definitions.hex_5d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSumCosetLattice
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
open GlobalTheory.BoxLattice GlobalTheory.EvAdm
noncomputable section
open GlobalTheory GlobalTheory.ThetaCoset
open GlobalTheory.BoxLattice GlobalTheory.EvAdm
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.ThetaCoset.ratFin_mem_scaledInt_iff {a : F} (ha : a ≠ 0) (ξ : κ → F) :
    ratFin F κ ξ ∈ scaledInt F κ a ↔ ∃ b : κ → 𝓞 F, ξ = fun i => a * (b i : F) := by sorry
