-- Prove2me | Theorems.hex_86.hex_cf.Thm_GlobalTheory_TwAtt_mem_iff
-- name    : GlobalTheory.TwAtt.mem_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T11:29:43.531861+00:00
-- url     : https://prove2.me/theorems/86cf6ca8-abe4-50c1-a493-90bead927c28
-- title:
--   Tw Att: mem iff
-- statement:
--   The Tw Att construction uses the mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CharpolySmulMap.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CharpolySmulMap.lean#L15-L22

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_fd.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharpolySmulMap
import Theorems.hex_0e.hex_3c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_mem_iff
import Theorems.hex_ee.hex_89.Thm_Formalism_L2_SG_Pf_RedBasicsPf_mem_iff
import Theorems.hex_49.hex_35.Thm_Formalism_L2_Th1_F_Cm1_mem_iff
import Theorems.hex_48.hex_a6.Thm_GlobalTheory_Algebraise_Rel_mem_iff
import Theorems.hex_bd.hex_4b.Thm_GlobalTheory_CMLattice_mem_iff
import Theorems.hex_90.hex_48.Thm_GlobalTheory_FlagBundle_Fr_mem_iff
import Theorems.hex_7e.hex_4c.Thm_GlobalTheory_IdemPrime_mem_iff
import Theorems.hex_ea.hex_e4.Thm_GlobalTheory_KeyKa_KosBasis_mem_iff
import Theorems.hex_86.hex_7b.Thm_GlobalTheory_SecRingIso_mem_iff
import Theorems.hex_28.hex_f0.Thm_GlobalTheory_TwistDet_IsSub_mem_iff
import Theorems.hex_f6.hex_db.Thm_GlobalTheory_UnifCompare_mem_iff
import Theorems.hex_ec.hex_22.Thm_GlobalTheory_UnitarySplit_mem_iff
import Theorems.hex_8a.hex_29.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_mem_iff
import Theorems.hex_3c.hex_12.Thm_SpanPowerIntegral_Bridge_RingBasics_SpanPowerIntegralLemmas_mem_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 CongruenceSubgroup
open scoped Matrix MatrixGroups ModularForm
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.TwAtt

theorem GlobalTheory.TwAtt.mem_iff (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) : (n : 𝓞 ℚ) ∈ v.asIdeal ↔ normV v ∣ n := by sorry
