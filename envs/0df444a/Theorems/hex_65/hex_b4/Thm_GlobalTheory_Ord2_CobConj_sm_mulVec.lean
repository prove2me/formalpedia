-- Prove2me | Theorems.hex_65.hex_b4.Thm_GlobalTheory_Ord2_CobConj_sm_mulVec
-- name    : GlobalTheory.Ord2.CobConj.sm_mulVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T11:18:12.899538+00:00
-- url     : https://prove2.me/theorems/65b45cd8-5d3b-5325-88a0-c924945df6be
-- title:
--   Cob Conj: sm mul Vec
-- statement:
--   The Cob Conj construction uses the sm mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoboundaryInertiaIndependent.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoboundaryInertiaIndependent.lean#L40-L44

import Mathlib
import Definitions.hex_98.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulMemAdd
import Definitions.hex_db.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointCondIffRhoOfGoodPoint
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Definitions.hex_14.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAlgebraMapPadicIntLeOne
import Definitions.hex_19.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryInertiaIndependent
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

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
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.CobConj
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.CobConj.sm_mulVec (c : Coef l) {n : ℕ} {M : Matrix (Fin 2) (Fin 2) (Qbar l)} (hM : ∀ i j, M i j ∈ c.O)
    {a : Fin 2 → Qbar l} (ha : Sm n a) : Sm n (M *ᵥ a) := by sorry
