-- Prove2me | Theorems.hex_d3.hex_f5.Thm_GlobalTheory_CMVal_LatLoc_mul_mem_hatO
-- name    : GlobalTheory.CMVal.LatLoc.mul_mem_hatO
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:36:39.54413+00:00
-- url     : https://prove2.me/theorems/d3f58216-a7da-5ed4-b97e-3974f4a73c50
-- title:
--   Lat Loc: mul mem hat O
-- statement:
--   The Lat Loc construction uses the mul mem hat O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicLatticeOrderCoprimeIndex.lean#L34-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicLatticeOrderCoprimeIndex.lean#L34-L57

import Mathlib
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelicRingClassLatticeOneEqOrder
import Definitions.hex_7b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderIffPlacewise
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IdempotentAdelesAndSmallAdelicMatrices
import Definitions.hex_f5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLatticeOrderCoprimeIndex
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ad.hex_48.Thm_GlobalTheory_CMVal_PicFin_mul_mem_hatO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex GlobalTheory.CMVal.Euler
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.LatLoc
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CMVal.LatLoc.mul_mem_hatO [IsCMField E] {c : Ideal (OF E)} (hc : c ≠ ⊥) {l : ℕ} {u : Af E}
    (hu : ∀ P : HeightOneSpectrum (𝓞 E), (l : 𝓞 E) ∈ P.asIdeal → u P = 1) {n : ℕ}
    (hn : ∀ w : HeightOneSpectrum (𝓞 E), (l : 𝓞 E) ∉ w.asIdeal →
      Valued.v ((n : Af E) w) ≤ WithZero.exp (-(multiplicity w.asIdeal (Ideal.map (algebraMap (OF E) (𝓞 E)) c) : ℤ)) ∧
      Valued.v ((n : Af E) w) * Valued.v (u w) ≤
        WithZero.exp (-(multiplicity w.asIdeal (Ideal.map (algebraMap (OF E) (𝓞 E)) c) : ℤ)))
    {z : Af E} (hz : z ∈ hatO c) : (n : Af E) * z * u ∈ hatO c := by sorry
