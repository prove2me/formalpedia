-- Prove2me | Theorems.hex_c2.hex_c7.Thm_GlobalTheory_SBRestrProd_exists_levSub_subset
-- name    : GlobalTheory.SBRestrProd.exists_levSub_subset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:49:28.27805+00:00
-- url     : https://prove2.me/theorems/c2c7bf14-f771-52a6-8126-8823f96a678a
-- title:
--   SBRestr Prod: exists lev Sub subset
-- statement:
--   The SBRestr Prod construction uses the exists lev Sub subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzFunctionFactorizableSum.lean#L36-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzFunctionFactorizableSum.lean#L36-L52

import Mathlib
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_a7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatInvariantUnderIntegralLattice
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_29.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFunctionFactorizableSum
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.DblEval
noncomputable section
open GlobalTheory GlobalTheory.SBRestrProd
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.SBRestrProd.exists_levSub_subset (V : Set (κ → Af F)) (hV : V ∈ 𝓝 (0 : κ → Af F)) :
    ∃ d : 𝓞 F, d ≠ 0 ∧ ((levSub (κ := κ) d : AddSubgroup (κ → Af F)) : Set (κ → Af F)) ⊆ V := by sorry
