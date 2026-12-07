-- Prove2me | Theorems.hex_83.hex_e4.Thm_GlobalTheory_BoxLattice_psi_fin_rat
-- name    : GlobalTheory.BoxLattice.psi_fin_rat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:04:48.25587+00:00
-- url     : https://prove2.me/theorems/83e4cbc0-54c7-5b51-bdd8-70c7b5f59141
-- title:
--   Box Lattice: psi fin rat
-- statement:
--   The Box Lattice construction uses the psi fin rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiFinRat.lean#L40-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiFinRat.lean#L40-L49

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_66.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTracePairingBilinearNondegenerate
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_01.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiFinRat
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi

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
open GlobalTheory GlobalTheory.BoxLattice
variable (F : Type) [Field F] [NumberField F] (κ : Type)
variable {F κ}

theorem GlobalTheory.BoxLattice.psi_fin_rat {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) [Fintype κ] (ρ z : κ → F) :
    ψ (pairA F 0 (ratFin F κ ρ ⬝ᵥ ratFin F κ z)) =
      Complex.exp (2 * Real.pi * Complex.I * (GlobalTheory.VacLn.trPair F κ (ratInf F κ ρ) (ratInf F κ z) : ℂ)) := by sorry
