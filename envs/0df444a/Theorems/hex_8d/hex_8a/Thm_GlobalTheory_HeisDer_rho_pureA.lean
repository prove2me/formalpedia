-- Prove2me | Theorems.hex_8d.hex_8a.Thm_GlobalTheory_HeisDer_rho_pureA
-- name    : GlobalTheory.HeisDer.rho_pureA
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:39:11.254003+00:00
-- url     : https://prove2.me/theorems/8d8ae145-28af-579c-a2b3-ef40ffe75419
-- title:
--   Heis Der: rho pure A
-- statement:
--   The Heis Der construction uses the rho pure A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchHeisenbergDerivativesExist.lean#L172-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchHeisenbergDerivativesExist.lean#L172-L226

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_df.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSeminormTranslateSubLineDerivLeStatement
import Definitions.hex_e3.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSeminormLinearPhaseSecondOrderLeStatement
import Definitions.hex_ca.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSeminormSmulLeftLinearPhaseLeStatement
import Definitions.hex_fc.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativesExist
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels SchwartzMap
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.HeisDer
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.HeisDer.rho_pureA [Invertible (2 : AF F)] {W : Type} [AddCommGroup W] [Module (AF F) W] {B : W → W → AF F}
    (d : Darboux B κ) (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ) (u : W) (t : ℝ) (f : SInf F κ)
    (g : (κ → IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) → ℂ) :
    d.rho ψ (realAd F t • u) (pureA F f g) =
      pureA F (SchwartzMap.smulLeftCLM ℂ (fun x => Complex.exp (-(2 * Real.pi * Complex.I) * ((t * trL (fun i => evI F ((d.e u).2 i)) x + t ^ 2 * (1 / 2 * Algebra.trace ℝ (mixedEmbedding.mixedSpace F) ((fun i => evI F ((d.e u).1 i)) ⬝ᵥ (fun i => evI F ((d.e u).2 i)))) : ℝ) : ℂ)))
        (SchwartzMap.compSubConstCLM ℂ (-(t • fun i => evI F ((d.e u).1 i))) f)) g := by sorry
