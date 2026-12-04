-- Prove2me | Theorems.hex_4a.hex_5b.Thm_Formalism_L2_S_S7_ZsCovFin_stab_iff
-- name    : Formalism.L2.S.S7.ZsCovFin.stab_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:01:51.885715+00:00
-- url     : https://prove2.me/theorems/4a5be901-91eb-57a4-ae55-53979aaa3b32
-- title:
--   Zs Cov Fin: stab iff
-- statement:
--   The Zs Cov Fin construction uses the stab iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirVolumeRatios/VolumeClassRepresentatives/ZsCovFin.lean#L119-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirVolumeRatios/VolumeClassRepresentatives/ZsCovFin.lean#L119-L136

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

theorem Formalism.L2.S.S7.ZsCovFin.stab_iff (L : Submodule (𝓞 E) (Fin n → E)) (M : Matrix (Fin n) (Fin n) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F ⊗[F] E))
    (M' : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.MainNotions.S.Af F)) (hM : M' = M.map swp) :
    (∀ y, y ∈ latHat F E (L : Set (Fin n → E)) ↔ Matrix.mulVec M y ∈ latHat F E (L : Set (Fin n → E))) ↔
      ∀ z, z ∈ lamAf (F := F) L ↔ Matrix.mulVec M' z ∈ lamAf (F := F) L := by sorry
