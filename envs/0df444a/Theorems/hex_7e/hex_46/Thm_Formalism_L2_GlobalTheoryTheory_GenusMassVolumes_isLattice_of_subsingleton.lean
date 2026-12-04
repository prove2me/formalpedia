-- Prove2me | Theorems.hex_7e.hex_46.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_isLattice_of_subsingleton
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.isLattice_of_subsingleton
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:03:59.723117+00:00
-- url     : https://prove2.me/theorems/7e4635d5-8af5-5516-a723-be0504c2aaac
-- title:
--   Genus Mass Volumes: is Lattice of subsingleton
-- statement:
--   The Genus Mass Volumes construction uses the is Lattice of subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PClassZero.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PClassZero.lean#L17-L21

import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_7a.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.isLattice_of_subsingleton [Subsingleton V] (L : Submodule (𝓞 K) V) : Submodule.IsLattice K L := by sorry
