-- Prove2me | Theorems.hex_64.hex_5d.Thm_GlobalTheory_FinPlLoc_placeIdempotent_integral_smul_mem_latticeCompletionAtPlace
-- name    : GlobalTheory.FinPlLoc.placeIdempotent_integral_smul_mem_latticeCompletionAtPlace
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:01:08.00056+00:00
-- url     : https://prove2.me/theorems/645d71b4-953b-5dcf-b6c2-8ef3a7c7d618
-- title:
--   Fin Pl Loc: place Idempotent integral smul mem lattice Completion At Place
-- statement:
--   The Fin Pl Loc construction uses the place Idempotent integral smul mem lattice Completion At Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdelicPointComponentsAtPlacesLatticesVacua.lean#L432-L461
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdelicPointComponentsAtPlacesLatticesVacua.lean#L432-L461

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.FinPlLoc
variable {D : D7}

theorem GlobalTheory.FinPlLoc.placeIdempotent_integral_smul_mem_latticeCompletionAtPlace {S : HSp D} {L : Lat S} {P : Pl D → Prop} (v : Pl D) {z : Af D.host.F ⊗[D.host.F] D.host.E}
    (hz : z ∈ intAE D) {y : Fin S.rank → AE D} (hy : y ∈ latV S L P) :
    (idem D (· = v) * finIn D z) • y ∈ latV S L (· = v) := by sorry
