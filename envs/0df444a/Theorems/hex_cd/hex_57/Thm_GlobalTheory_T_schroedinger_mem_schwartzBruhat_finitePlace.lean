-- Prove2me | Theorems.hex_cd.hex_57.Thm_GlobalTheory_T_schroedinger_mem_schwartzBruhat_finitePlace
-- name    : GlobalTheory.T.schroedinger_mem_schwartzBruhat_finitePlace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T21:00:41.575192+00:00
-- url     : https://prove2.me/theorems/cd57084e-897d-50c7-819a-ca65cf85a95c
-- title:
--   T: schroedinger mem schwartz Bruhat finite Place
-- statement:
--   The T construction uses the schroedinger mem schwartz Bruhat finite Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchroedingerMemSchwartzBruhatFinitePlaceStatement.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchroedingerMemSchwartzBruhatFinitePlaceStatement.lean#L26-L29

import Mathlib
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerMemSchwartzBruhatFinitePlace
import Mathlib
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_85.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnitaryConjugation
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTriple
import Definitions.hex_de.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareStanding
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_71.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantHeisenbergLatticeVacuumFunction
import Definitions.hex_ca.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplittingSplitOm
import Definitions.hex_9e.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerMemSchwartzBruhatFinitePlaceStatement
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open Classical
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ alpha beta Num skewGram blk conjU)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model HasExp SplitsFully Chars)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open scoped GlobalTheory.VacAny
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.schroedinger_mem_schwartzBruhat_finitePlace : ∀ {F : Type} [Field F] [NumberField F] (v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F) (ψ : AddChar (Fv F v) ℂ),
    Continuous ψ → ∀ {κ : Type} [Fintype κ] (w : (κ → Fv F v) × (κ → Fv F v)) (φ : (κ → Fv F v) → ℂ),
    φ ∈ GlobalTheory.WeilM.SB (κ → Fv F v) → GlobalTheory.WeilM.schr ψ w φ ∈ GlobalTheory.WeilM.SB (κ → Fv F v) := by sorry
