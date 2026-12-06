-- Prove2me | Theorems.hex_93.hex_d1.Thm_GlobalTheory_SBRestrProd_locInd_eq_stdInd
-- name    : GlobalTheory.SBRestrProd.locInd_eq_stdInd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:51:19.281186+00:00
-- url     : https://prove2.me/theorems/93d1822a-893d-5f6f-a91e-ed9e643331ab
-- title:
--   SBRestr Prod: loc Ind eq std Ind
-- statement:
--   The SBRestr Prod construction uses the loc Ind eq std Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzFunctionFactorizableSum.lean#L132-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzFunctionFactorizableSum.lean#L132-L146

import Mathlib
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_a7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatInvariantUnderIntegralLattice
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_29.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFunctionFactorizableSum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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

theorem GlobalTheory.SBRestrProd.locInd_eq_stdInd (d : 𝓞 F) (hd : d ≠ 0) (a : κ → Af F) (v : Pl F)
    (h1 : algebraMap F (Fv F v) ((d : F)⁻¹) ∈ v.adicCompletionIntegers F)
    (h2 : ∀ i, evalV F v (a i) ∈ v.adicCompletionIntegers F) : locInd d a v = stdInd F κ v := by sorry
