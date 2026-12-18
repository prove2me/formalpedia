-- Prove2me | Theorems.hex_95.hex_20.Thm_GlobalTheory_Ord2_SrcConj_isSSRep_conj
-- name    : GlobalTheory.Ord2.SrcConj.isSSRep_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T10:12:58.112575+00:00
-- url     : https://prove2.me/theorems/9520cff5-9ab1-5175-a395-263f892080e6
-- title:
--   Src Conj: is SSRep conj
-- statement:
--   The Src Conj construction uses the is SSRep conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SrcOfRepIso.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SrcOfRepIso.lean#L19-L27

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_27.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLatticeComplement
import Definitions.hex_06.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SrcOfRepIso
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_ba.hex_2b.Thm_Formalism_MainNotions_SumRepresentations_isSSRep_conj
import Theorems.hex_17.hex_b8.Thm_GlobalTheory_Proof_SemisimpleRepresentationIntegralConjugate_isSSRep_conj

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
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.SrcConj
variable {Γ k : Type} [Group Γ] [Field k] {n : ℕ}

theorem GlobalTheory.Ord2.SrcConj.isSSRep_conj (r r' : Γ →* GL (Fin n) k) (g : GL (Fin n) k) (h : ∀ s, r' s = g * r s * g⁻¹)
    (hr : IsSSRep r) : IsSSRep r' := by sorry
