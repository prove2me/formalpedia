-- Prove2me | Theorems.hex_84.hex_ac.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_volume_mass_all_ranks
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.volume_mass_all_ranks
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T00:30:21.78001+00:00
-- url     : https://prove2.me/theorems/84ac0b4e-4a03-5d7b-80c0-c34aa1bad891
-- title:
--   Genus Mass Volumes: volume mass all ranks
-- statement:
--   The Genus Mass Volumes construction uses the volume mass all ranks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PacketStatementOfIndependence.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PacketStatementOfIndependence.lean#L25-L26

import Definitions.hex_73.hex_e5.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PacketStatementOfGenusClasses
import Definitions.hex_b1.hex_6a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryClassMassHermitian
import Definitions.hex_82.hex_3f.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PacketStatementOfIndependence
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.volume_mass_all_ranks (D : D7) (hT : VolTie D) (hG : GenusMassStd D) (n : ℕ) : volumeAtLevelZero D n := by sorry
