-- Prove2me | Theorems.hex_6f.hex_29.Thm_GlobalTheory_LastColLat_topLast_stab
-- name    : GlobalTheory.LastColLat.topLast_stab
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:08:26.8402+00:00
-- url     : https://prove2.me/theorems/6f299624-8112-5900-b634-253116648c35
-- title:
--   Last Col Lat: top Last stab
-- statement:
--   The Last Col Lat construction uses the top Last stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ColPtInvMemStdLatIff.lean#L93-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ColPtInvMemStdLatIff.lean#L93-L105

import Mathlib
import Definitions.hex_59.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowShiftEq
import Definitions.hex_32.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevRowSuccInfUA
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteEmbeddingMemStabilizerAuxiliaryLatticeStatement
import Definitions.hex_d1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColPtInvMemStdLatIff
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.LastVertexInv GlobalTheory.LastVertexMove
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.LastColLat
open Matrix
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}

theorem GlobalTheory.LastColLat.topLast_stab (N : Std G U) (g : FinPt G (.top D.R.m))
    (hg : Lev.finE (G.V (.top D.R.m)) g.1 ∈
      Formalism.UG.stabGL (Formalism.L2.Herm.hatL (F := D.host.F) (colLat (N.fr (.top D.R.m))))) :
    Lev.finE (G.V (.top ((lastIx D : ℕ) + 1))) (topLast g).1 ∈
      Formalism.UG.stabGL (Formalism.L2.Herm.hatL (F := D.host.F) (colLat (N.fr (.top ((lastIx D : ℕ) + 1))))) := by sorry
