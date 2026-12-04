-- Prove2me | Theorems.hex_b7.hex_7e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_class_map_archimedean
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.class_map_archimedean
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:28:15.49688+00:00
-- url     : https://prove2.me/theorems/b77ef74e-5138-5eab-81b9-2d08f65daad2
-- title:
--   Trace Integrality: class map archimedean
-- statement:
--   The Trace Integrality construction uses the class map archimedean property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ClassMapArchimedean.lean#L125-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ClassMapArchimedean.lean#L125-L126

import Definitions.hex_f4.hex_cb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PacketOfFrameDegree
import Definitions.hex_27.hex_e9.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PTenFrames
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
import Definitions.hex_db.hex_c0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ClassMapArchimedean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain MvPolynomial
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.MainNotions.flipTwoThree Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col Formalism.BasicNotions.SkeletonIndexLemmas
open Formalism.LFunctionChainParameters.slopeLatticeData (FinPl)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} (CV : ColVal D u)

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.class_map_archimedean (D : D7) : ClassMapT D := by sorry
