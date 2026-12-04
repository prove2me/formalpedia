-- Prove2me | Theorems.hex_bc.hex_6e.Thm_GlobalTheory_OffPartLattice_finE_cut_mem_St
-- name    : GlobalTheory.OffPartLattice.finE_cut_mem_St
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:02:05.694132+00:00
-- url     : https://prove2.me/theorems/bc6ecfb7-93a0-5cf4-b3c5-ceb9c964d3cc
-- title:
--   Off Part Lattice: fin E cut mem St
-- statement:
--   The Off Part Lattice construction uses the fin E cut mem St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OffPlacesPartMovedLevelKeepsStandardHomLattice.lean#L170-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OffPlacesPartMovedLevelKeepsStandardHomLattice.lean#L170-L190

import Mathlib
import Definitions.hex_37.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmulMtCutPartCompl
import Definitions.hex_30.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeStabilizerOfLocalIntegralInBasis
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OffPlacesPartMovedLevelKeepsStandardHomLattice
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.OffPartLattice
open GlobalTheory.StdFrames Matrix
variable {D : D7}

theorem GlobalTheory.OffPartLattice.finE_cut_mem_St (V : HSp D) (β Uf K : GL (Fin V.rank) (Lev.EAf D)) (g : GA D V) (hg : Lev.finE V g = Uf⁻¹ * K * Uf)
    {P : Finset (Pl D.host.E)} {e : AE D} (he : IsIdemSum e P)
    (hK : ∀ Q : Pl D.host.E, (∀ w ∈ P, Q.under (𝓞 D.host.F) ≠ w.under (𝓞 D.host.F)) →
      inBasis rfl β Q K ∈ GlobalTheory.SplitWeil.KO (Kw Q) (Fin V.rank)) :
    Lev.finE V (cutPart (1 - (e + cA D e)) V g) ∈ St (Uf⁻¹ * β) := by sorry
