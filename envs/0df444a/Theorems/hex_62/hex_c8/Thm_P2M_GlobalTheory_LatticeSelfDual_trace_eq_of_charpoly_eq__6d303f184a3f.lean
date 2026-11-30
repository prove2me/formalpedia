-- Prove2me | Theorems.hex_62.hex_c8.Thm_P2M_GlobalTheory_LatticeSelfDual_trace_eq_of_charpoly_eq__6d303f184a3f
-- name    : P2M_GlobalTheory_LatticeSelfDual_trace_eq_of_charpoly_eq__6d303f184a3f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:13:23.901228+00:00
-- url     : https://prove2.me/theorems/62c880c2-b30d-5c5a-90fd-2860ae61fc17
-- title:
--   P2 M Global Theory Lattice Self Dual trace eq of charpoly eq  6d303f184a3f: P2 M Global Theory Lattice Self Dual trace eq of charpoly eq  6d303f184a3f
-- statement:
--   The P2 M Global Theory Lattice Self Dual trace eq of charpoly eq  6d303f184a3f construction uses the P2 M Global Theory Lattice Self Dual trace eq of charpoly eq  6d303f184a3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelfDualLatticeOfConjDualCharpoly.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelfDualLatticeOfConjDualCharpoly.lean#L17-L21

import Mathlib
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CcSymmAlgebraMapHost
import Definitions.hex_04.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLinearMapOfTraceEq
import Definitions.hex_78.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelfDualLatticeOfConjDualCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatticeSelfDual
open GlobalTheory.TripleGal Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open GlobalTheory.AntiRamConj

theorem P2M_GlobalTheory_LatticeSelfDual_trace_eq_of_charpoly_eq__6d303f184a3f {K : Type} [CommRing K] [Nontrivial K] {n : ℕ} {A B : Matrix (Fin n) (Fin n) K}
    (h : A.charpoly = B.charpoly) : A.trace = B.trace := by sorry

alias «GlobalTheory».«LatticeSelfDual».«trace_eq_of_charpoly_eq'» := P2M_GlobalTheory_LatticeSelfDual_trace_eq_of_charpoly_eq__6d303f184a3f
