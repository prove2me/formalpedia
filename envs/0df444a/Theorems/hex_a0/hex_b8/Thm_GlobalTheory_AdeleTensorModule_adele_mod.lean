-- Prove2me | Theorems.hex_a0.hex_b8.Thm_GlobalTheory_AdeleTensorModule_adele_mod
-- name    : GlobalTheory.AdeleTensorModule.adele_mod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:37:43.741828+00:00
-- url     : https://prove2.me/theorems/a0b8e6df-1d91-5a4a-a4ff-93b32584dcea
-- title:
--   Adele Tensor Module: adele mod
-- statement:
--   The Adele Tensor Module construction uses the adele mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdeleMod.lean#L11-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdeleMod.lean#L11-L35

import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_34.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleMod
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.AdeleTensorModule

theorem GlobalTheory.AdeleTensorModule.adele_mod (F : Type) [Field F] [NumberField F] (N : ℕ) (hN : 1 ≤ N)
    (y : FiniteAdeleRing (𝓞 F) F) (hy : y ∈ Formalism.UG.intAd F) :
    ∃ a : 𝓞 F, ∃ w ∈ Formalism.UG.intAd F,
      y = algebraMap F (FiniteAdeleRing (𝓞 F) F) (a : F) + (N : FiniteAdeleRing (𝓞 F) F) * w := by sorry
