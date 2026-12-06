-- Prove2me | Theorems.hex_9d.hex_e3.Thm_GlobalTheory_VacAvg_eventually_schr_fix
-- name    : GlobalTheory.VacAvg.eventually_schr_fix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T21:16:40.956483+00:00
-- url     : https://prove2.me/theorems/9de3ba0f-ee30-5358-8c7f-6cbb6d4f8bdf
-- title:
--   Vac Avg: eventually schr fix
-- statement:
--   The Vac Avg construction uses the eventually schr fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleLatticeInvariantSchwartzGlobal.lean#L41-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleLatticeInvariantSchwartzGlobal.lean#L41-L65

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_1f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTensorSkewHermitianLatticeOpenCompact
import Definitions.hex_71.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantHeisenbergLatticeVacuumFunction
import Definitions.hex_95.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactOpenAddSubgroup
import Definitions.hex_ca.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplittingSplitOm
import Definitions.hex_0b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLatticeInvariantSchwartzGlobal
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Classical
open scoped GlobalTheory.VacAny
open Topology
noncomputable section
open GlobalTheory GlobalTheory.VacAvg

theorem GlobalTheory.VacAvg.eventually_schr_fix {F : Type} [Field F] [NumberField F] (v : Pl F) (ψ : AddChar (Fv F v) ℂ)
    (hψ : Continuous ψ) {κ : Type} [Fintype κ] {f : (κ → Fv F v) → ℂ} (hf : f ∈ SB (κ → Fv F v)) :
    ∀ᶠ z in 𝓝 (0 : (κ → Fv F v) × (κ → Fv F v)), schr ψ z f = f := by sorry
