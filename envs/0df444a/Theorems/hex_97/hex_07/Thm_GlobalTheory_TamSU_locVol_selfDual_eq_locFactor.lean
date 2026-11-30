-- Prove2me | Theorems.hex_97.hex_07.Thm_GlobalTheory_TamSU_locVol_selfDual_eq_locFactor
-- name    : GlobalTheory.TamSU.locVol_selfDual_eq_locFactor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:35:18.551319+00:00
-- url     : https://prove2.me/theorems/970763c4-dcfe-5867-8d8f-fa0494ed303e
-- title:
--   Tam SU: loc Vol self Dual eq loc Factor
-- statement:
--   The Tam SU construction uses the loc Vol self Dual eq loc Factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalVolumeEqLocalFactor.lean#L12-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalVolumeEqLocalFactor.lean#L12-L35

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_7b.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCountRecursionStatement
import Definitions.hex_4e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCountOneEqResidueOrderStatement
import Definitions.hex_81.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalVolumeEqLocalFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
open GlobalTheory GlobalTheory.TamSU

theorem GlobalTheory.TamSU.locVol_selfDual_eq_locFactor : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ)
    (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)), 2 ≤ r → Unr E → SelfDualLat G Λ →
    ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)),
      locVol (IsCMField.complexConj E).toAlgHom Gᵀ Λ v = locFactor E r v := by sorry
