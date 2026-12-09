-- Prove2me | Theorems.hex_54.hex_03.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ClosedKudlaFamilyStandardLattice_landherrHasse_of_sig
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClosedKudlaFamilyStandardLattice.landherrHasse_of_sig
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T17:24:39.089247+00:00
-- url     : https://prove2.me/theorems/5403722a-6e9f-5264-a5a9-bc1af59bcc93
-- title:
--   Closed Kudla Family Standard Lattice: landherr Hasse of sig
-- statement:
--   The Closed Kudla Family Standard Lattice construction uses the landherr Hasse of sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PacketStatementOfGenusClasses.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PacketStatementOfGenusClasses.lean#L27-L36

import Definitions.hex_09.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_ConcTop
import Definitions.hex_03.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PNamed
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassItems
import Definitions.hex_17.hex_86.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_LocalEndomorphismContinuous
import Definitions.hex_4e.hex_bf.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountRec
import Definitions.hex_73.hex_e5.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PacketStatementOfGenusClasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClosedKudlaFamilyStandardLattice
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.StandardLattice Formalism.L2.GlobalTheoryTheory.ConcTop
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClosedKudlaFamilyStandardLattice.landherrHasse_of_sig (D : D7) (hL : LandherrSig D) : LandherrHasse D := by sorry
