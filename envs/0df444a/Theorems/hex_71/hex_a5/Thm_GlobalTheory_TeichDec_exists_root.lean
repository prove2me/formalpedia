-- Prove2me | Theorems.hex_71.hex_a5.Thm_GlobalTheory_TeichDec_exists_root
-- name    : GlobalTheory.TeichDec.exists_root
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T15:45:28.253453+00:00
-- url     : https://prove2.me/theorems/71a5c746-0391-572a-8aab-798fa8ea6083
-- title:
--   Teich Dec: exists root
-- statement:
--   The Teich Dec construction uses the exists root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TeichmullerDecompositionDirichletTwistedPower.lean#L71-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TeichmullerDecompositionDirichletTwistedPower.lean#L71-L94

import Mathlib
import Definitions.hex_5b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ChSumSubCMul
import Definitions.hex_0e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubOnePowThreeLe
import Definitions.hex_fe.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumUnitsPrimePowTeichmullerReindex
import Definitions.hex_26.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TeichmullerDecompositionDirichletTwistedPower
import Theorems.hex_9f.hex_ae.Thm_GlobalTheory_Ex_Specialise_exists_root
import Theorems.hex_46.hex_a5.Thm_GlobalTheory_InertResidue_exists_root
import Theorems.hex_5e.hex_42.Thm_GlobalTheory_IntDiv_exists_root
import Theorems.hex_71.hex_4c.Thm_GlobalTheory_IntegralJets_exists_root
import Theorems.hex_bf.hex_c7.Thm_GlobalTheory_MemLoc_FrobLaws_exists_root
import Theorems.hex_3c.hex_a6.Thm_GlobalTheory_MovedSplit_exists_root
import Theorems.hex_0b.hex_c6.Thm_GlobalTheory_NonPowerRoot_exists_root
import Theorems.hex_81.hex_e1.Thm_GlobalTheory_ResidueRoot_exists_root
import Theorems.hex_4b.hex_ba.Thm_GlobalTheory_ShortMove_exists_root
import Theorems.hex_27.hex_ef.Thm_GlobalTheory_SplitIdem_exists_root
import Theorems.hex_ab.hex_51.Thm_GlobalTheory_SplitPlace_exists_root
import Theorems.hex_6d.hex_30.Thm_GlobalTheory_TameKummer_exists_root
import Theorems.hex_53.hex_6e.Thm_GlobalTheory_ThetaEquiv_exists_root
import Theorems.hex_09.hex_69.Thm_GlobalTheory_TorsCoord_exists_root
import Theorems.hex_17.hex_8b.Thm_GlobalTheory_TwistTranslate_exists_root
import Theorems.hex_9c.hex_42.Thm_GlobalTheory_VacuumCharacter_exists_root
import Theorems.hex_da.hex_5e.Thm_ReciprocityTheory_PGsh_exists_root

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries GlobalTheory.KZ.Cmp
open GlobalTheory GlobalTheory.TeichDec
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.TeichDec.exists_root {c : ℕ} (hc : ¬ l ∣ c) : ∃ z : ℤ_[l], z ^ (l - 1) = 1 ∧ (l : ℤ_[l]) ∣ z - c := by sorry
