-- Prove2me | Theorems.hex_68.hex_d1.Thm_Formalism_L2_S_S7_ZsCovFin_mul_mem_latHat
-- name    : Formalism.L2.S.S7.ZsCovFin.mul_mem_latHat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:01:33.012561+00:00
-- url     : https://prove2.me/theorems/68d1fe94-8ab4-585c-9974-7df5161b5ab6
-- title:
--   Zs Cov Fin: mul mem lat Hat
-- statement:
--   The Zs Cov Fin construction uses the mul mem lat Hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirVolumeRatios/VolumeClassRepresentatives/ZsCovFin.lean#L25-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirVolumeRatios/VolumeClassRepresentatives/ZsCovFin.lean#L25-L40

import Definitions.hex_36.hex_24.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasLev
import Definitions.hex_63.hex_35.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.ZsCovFin
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem Formalism.L2.S.S7.ZsCovFin.mul_mem_latHat (L : Set (Fin n → E)) (c : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F ⊗[F] E)
    (hc : ∀ a ∈ intAf F, ∀ x ∈ L, (fun i => c * (a ⊗ₜ[F] x i)) ∈ latHat F E L)
    {w : Fin n → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F ⊗[F] E} (hw : w ∈ latHat F E L) : (fun i => c * w i) ∈ latHat F E L := by sorry
