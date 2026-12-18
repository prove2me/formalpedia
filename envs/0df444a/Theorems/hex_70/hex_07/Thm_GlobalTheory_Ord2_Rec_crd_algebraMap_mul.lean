-- Prove2me | Theorems.hex_70.hex_07.Thm_GlobalTheory_Ord2_Rec_crd_algebraMap_mul
-- name    : GlobalTheory.Ord2.Rec.crd_algebraMap_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T09:58:52.494684+00:00
-- url     : https://prove2.me/theorems/7007b04f-3427-51cb-8ec2-1d40c0efdf32
-- title:
--   Rec: crd algebra Map mul
-- statement:
--   The Rec construction uses the crd algebra Map mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsQuotientMapToGSProd.lean#L48-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsQuotientMapToGSProd.lean#L48-L54

import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_c9.hex_59.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_NormLeOneOfIntegralInt
import Definitions.hex_9f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsQuotientMapToGSProd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.Rec
variable {l : ℕ} [Fact l.Prime] (c : Coef l)
variable {c}

theorem GlobalTheory.Ord2.Rec.crd_algebraMap_mul {n : ℕ} (i : Ix c) (a : ℤ_[l]) {x : Qbar l} (hx : x ∈ c.O) :
    crd c n i (algebraMap ℤ_[l] (Qbar l) a * x) = PadicInt.toZModPow n a * crd c n i x := by sorry
