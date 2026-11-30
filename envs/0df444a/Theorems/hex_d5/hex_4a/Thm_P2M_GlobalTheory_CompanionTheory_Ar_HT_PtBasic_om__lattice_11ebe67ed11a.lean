-- Prove2me | Theorems.hex_d5.hex_4a.Thm_P2M_GlobalTheory_CompanionTheory_Ar_HT_PtBasic_om__lattice_11ebe67ed11a
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_HT_PtBasic_om__lattice_11ebe67ed11a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:48:11.902232+00:00
-- url     : https://prove2.me/theorems/d54afbe2-3f3a-54bd-9b48-a2d0e78034cf
-- title:
--   P2 M Global Theory Companion Theory Ar HT Pt Basic om  lattice 11ebe67ed11a: P2 M Global Theory Companion Theory Ar HT Pt Basic om  lattice 11ebe67ed11a
-- statement:
--   The P2 M Global Theory Companion Theory Ar HT Pt Basic om  lattice 11ebe67ed11a construction uses the P2 M Global Theory Companion Theory Ar HT Pt Basic om  lattice 11ebe67ed11a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TwoMulFinrank.lean#L58-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TwoMulFinrank.lean#L58-L65

import Mathlib
import Definitions.hex_c1.hex_ee.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OmStable
import Definitions.hex_97.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwoMulFinrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
open Module NumberField
open GlobalTheory.CompanionTheory.Ar.HT.PtBasic
variable {C O : Type} [Field C] [CommRing O] [Algebra O C] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {κ : O} {N : ℕ}
  {V Ω : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
  [AddCommGroup Ω] [Module C Ω] [Module O Ω] [IsScalarTower O C Ω]
  (P : HTPoint C O c κ N V Ω)

theorem P2M_GlobalTheory_CompanionTheory_Ar_HT_PtBasic_om__lattice_11ebe67ed11a : P.om'.IsLattice C := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«HT».«PtBasic».«om'_lattice» := P2M_GlobalTheory_CompanionTheory_Ar_HT_PtBasic_om__lattice_11ebe67ed11a
