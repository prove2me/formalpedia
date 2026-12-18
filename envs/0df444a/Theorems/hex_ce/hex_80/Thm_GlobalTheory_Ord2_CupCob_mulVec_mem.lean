-- Prove2me | Theorems.hex_ce.hex_80.Thm_GlobalTheory_Ord2_CupCob_mulVec_mem
-- name    : GlobalTheory.Ord2.CupCob.mulVec_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T11:15:13.821234+00:00
-- url     : https://prove2.me/theorems/ce806a03-443b-51c7-910a-d1a8966bd887
-- title:
--   Cup Cob: mul Vec mem
-- statement:
--   The Cup Cob construction uses the mul Vec mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupProductCoboundaryMod.lean#L66-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupProductCoboundaryMod.lean#L66-L69

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_5a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfIsIntegralPadicInt
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryMod
import Theorems.hex_ee.hex_96.Thm_Formalism_HermitianLattices_Ext_L3_HU_mulVec_mem
import Theorems.hex_b6.hex_d4.Thm_GlobalTheory_AdelicUnimod_mulVec_mem
import Theorems.hex_c9.hex_a2.Thm_GlobalTheory_UnitarySwap_mulVec_mem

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
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.CupCob
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.CupCob.mulVec_mem (c : Coef l) (M : Matrix (Fin 2) (Fin 2) (Qbar l)) (x : Fin 2 → Qbar l)
    (hM : ∀ i j, M i j ∈ c.O) (hx : ∀ i, x i ∈ c.O) (i : Fin 2) : (M *ᵥ x) i ∈ c.O := by sorry
