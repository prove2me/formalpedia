-- Prove2me | Theorems.hex_50.hex_43.Thm_GlobalTheory_T_adelic_functional_vanishing
-- name    : GlobalTheory.T.adelic_functional_vanishing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:22:32.925552+00:00
-- url     : https://prove2.me/theorems/50436cd4-55e6-5e53-ac20-9f7930f6fd31
-- title:
--   T: adelic functional vanishing
-- statement:
--   The T construction uses the adelic functional vanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicFunctionalVanishingStatement.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicFunctionalVanishingStatement.lean#L16-L20

import Mathlib
import Definitions.hex_18.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFunctionalVanishing
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModels
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariant
import Definitions.hex_2c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFunctionalVanishingStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adelic_functional_vanishing : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsStd ψ → ∀ (κ : Type) [Fintype κ] (Y₀ : Submodule F (κ → F)),
    ∀ l ∈ (adeleClass F).adm κ,
    (∀ (t : AF F), ∀ y ∈ Y₀, ∀ φ ∈ schA F κ, l (schr ψ (0, t • fun i => algebraMap F (AF F) (y i)) φ) = l φ) →
    ∀ Φ ∈ schA F κ, (∀ x : κ → AF F, (∀ y ∈ Y₀, x ⬝ᵥ (fun i => algebraMap F (AF F) (y i)) = 0) → Φ x = 0) → l Φ = 0 := by sorry
