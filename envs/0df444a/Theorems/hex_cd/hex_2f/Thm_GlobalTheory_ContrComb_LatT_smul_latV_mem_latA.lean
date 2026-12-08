-- Prove2me | Theorems.hex_cd.hex_2f.Thm_GlobalTheory_ContrComb_LatT_smul_latV_mem_latA
-- name    : GlobalTheory.ContrComb.LatT.smul_latV_mem_latA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T01:41:50.971591+00:00
-- url     : https://prove2.me/theorems/cd2fad1f-1a69-5b5c-822b-37bfe721add3
-- title:
--   Lat T: smul lat V mem lat A
-- statement:
--   The Lat T construction uses the smul lat V mem lat A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExtendByZeroRightMemCoreLattice.lean#L39-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExtendByZeroRightMemCoreLattice.lean#L39-L52

import Definitions.hex_d0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymplOHZeroRight
import Definitions.hex_4b.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMapsStatement
import Definitions.hex_e6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacuaStatement
import Definitions.hex_6b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtendByZeroRightMemCoreLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ContrComb GlobalTheory.ContrComb.LatT
variable {D : D7}

theorem GlobalTheory.ContrComb.LatT.smul_latV_mem_latA {S : HSp D} {L : Lat S} {P : Pl D → Prop} {a : D.host.E} (ha : a ∈ D.host.AA)
    {w : Fin S.rank → AE D} (hw : w ∈ latV S L P) :
    ((1 : AF D.host.F) ⊗ₜ[D.host.F] a : AE D) • w ∈ latA S L P := by sorry
