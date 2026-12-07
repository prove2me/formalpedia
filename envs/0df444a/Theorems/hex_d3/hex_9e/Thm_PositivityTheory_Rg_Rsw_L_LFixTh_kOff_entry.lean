-- Prove2me | Theorems.hex_d3.hex_9e.Thm_PositivityTheory_Rg_Rsw_L_LFixTh_kOff_entry
-- name    : PositivityTheory.Rg.Rsw.L.LFixTh.kOff_entry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:15:54.609702+00:00
-- url     : https://prove2.me/theorems/d39ea70c-a8e3-5d2a-961e-05ca81487962
-- title:
--   LFix Th: k Off entry
-- statement:
--   The LFix Th construction uses the k Off entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LFixThB.lean#L96-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LFixThB.lean#L96-L100

import Definitions.hex_a8.hex_b2.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixThA
import Definitions.hex_6b.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixW_C
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesCompactOfLocalBounds
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCharacterNormEulerFactorization
import Definitions.hex_82.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterConductorCondition
import Definitions.hex_6d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicAddCharEqArchimedeanMulFinprodLocal
import Definitions.hex_49.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLocalFieldDataExists
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_ae.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixThB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LFixTh
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open PositivityTheory.Rg.Rsw.L
variable {D : D7} {ρ p n : ℕ}

theorem PositivityTheory.Rg.Rsw.L.LFixTh.kOff_entry {S : Finset (Pl D)} {g : G D n} (hg : g ∈ KOff D n S) (k l : Fin (n + n)) :
    (∀ w, compInf D.host.F D.host.E w (mat g k l) = (1 : Matrix (Fin (n + n)) (Fin (n + n)) _) k l) ∧
    (∀ v ∈ S, cv D v (mat g k l) = (1 : Matrix (Fin (n + n)) (Fin (n + n)) _) k l) ∧
    (∀ v ∉ S, cv D v (mat g k l) ∈ intLoc D.host.F D.host.E v) := by sorry
