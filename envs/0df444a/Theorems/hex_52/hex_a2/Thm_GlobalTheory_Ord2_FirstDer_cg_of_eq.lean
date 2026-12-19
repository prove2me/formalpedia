-- Prove2me | Theorems.hex_52.hex_a2.Thm_GlobalTheory_Ord2_FirstDer_cg_of_eq
-- name    : GlobalTheory.Ord2.FirstDer.cg_of_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T11:44:45.689926+00:00
-- url     : https://prove2.me/theorems/52a2630f-3a3f-5ba3-9dc2-d21b484399bb
-- title:
--   First Der: cg of eq
-- statement:
--   The First Der construction uses the cg of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnramifiedCocycleKillsRoots.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnramifiedCocycleKillsRoots.lean#L22-L26

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_7c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemIneSmulIff
import Definitions.hex_5d.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSmulLeSelf
import Definitions.hex_c5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnramifiedCocycleKillsRoots
import Theorems.hex_71.hex_63.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_of_eq
import Theorems.hex_78.hex_05.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_cg_of_eq
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix Pointwise
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.FirstDer

theorem GlobalTheory.Ord2.FirstDer.cg_of_eq {l : ℕ} [Fact l.Prime] (c : Coef l) (n : ℕ) {a b z : Qbar l} (hz : z ∈ c.O)
    (h : a - b = ((l : ℕ) : Qbar l) ^ n * z) : Cg n a b := by sorry
