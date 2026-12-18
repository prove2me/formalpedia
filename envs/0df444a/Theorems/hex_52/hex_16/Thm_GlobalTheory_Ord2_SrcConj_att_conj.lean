-- Prove2me | Theorems.hex_52.hex_16.Thm_GlobalTheory_Ord2_SrcConj_att_conj
-- name    : GlobalTheory.Ord2.SrcConj.att_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T12:11:06.139759+00:00
-- url     : https://prove2.me/theorems/52160015-8189-5624-b4e3-6ac72b149509
-- title:
--   Src Conj: att conj
-- statement:
--   The Src Conj construction uses the att conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SrcOfRepIso.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SrcOfRepIso.lean#L29-L35

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_27.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLatticeComplement
import Definitions.hex_06.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SrcOfRepIso
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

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

theorem GlobalTheory.Ord2.SrcConj.att_conj {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ) {k' : ℕ}
    (f : Newform k') (V V' : G ℚ Ω →* GL (Fin 2) (Qbar l)) (g : GL (Fin 2) (Qbar l))
    (h : ∀ s, V' s = g * V s * g⁻¹) (hV : f.Att ι V) : f.Att ι V' := by sorry
