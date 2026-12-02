-- Prove2me | Theorems.hex_88.hex_50.Thm_GlobalTheory_KeyOriginNoeth_exists_point_of_closureFiniteEtale
-- name    : GlobalTheory.KeyOriginNoeth.exists_point_of_closureFiniteEtale
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T16:45:56.655492+00:00
-- url     : https://prove2.me/theorems/8850fcc1-4104-52e9-bacd-431f98240520
-- title:
--   Key Origin Noeth: exists point of closure Finite Etale
-- statement:
--   The Key Origin Noeth construction uses the exists point of closure Finite Etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPointClosureFiniteEtaleStrictHenselian.lean#L15-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPointClosureFiniteEtaleStrictHenselian.lean#L15-L79

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_ef.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EtaleFiniteStrictHenselianSplit
import Definitions.hex_ac.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointClosureFiniteEtaleStrictHenselian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.KeyOriginNoeth
open IsLocalRing Polynomial
open scoped TensorProduct

theorem GlobalTheory.KeyOriginNoeth.exists_point_of_closureFiniteEtale :
    ∀ (A R O B : Type) [CommRing A] [IsDomain A] [CommRing R] [IsLocalRing R] [Algebra A R]
    [CommRing O] [IsLocalRing O] [HenselianLocalRing O] [IsSepClosed (ResidueField O)] [CommRing B]
    (j : R →+* O) (β : O →+* B) (ψ : _root_.GlobalTheory.LocAcyc.GenFib A R →+* B),
    ψ.comp (algebraMap R (_root_.GlobalTheory.LocAcyc.GenFib A R)) = β.comp j →
    ∀ (D : Type) [CommRing D] [Algebra (_root_.GlobalTheory.LocAcyc.GenFib A R) D],
      Module.Finite (_root_.GlobalTheory.LocAcyc.GenFib A R) D → _root_.GlobalTheory.KeyOriginNoeth.ClosureFiniteEtale A R D →
      ∃ σ : D →+* B, σ.comp (algebraMap (_root_.GlobalTheory.LocAcyc.GenFib A R) D) = ψ := by sorry
