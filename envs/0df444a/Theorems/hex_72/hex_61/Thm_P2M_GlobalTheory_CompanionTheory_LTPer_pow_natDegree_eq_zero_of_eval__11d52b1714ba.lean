-- Prove2me | Theorems.hex_72.hex_61.Thm_P2M_GlobalTheory_CompanionTheory_LTPer_pow_natDegree_eq_zero_of_eval__11d52b1714ba
-- name    : P2M_GlobalTheory_CompanionTheory_LTPer_pow_natDegree_eq_zero_of_eval__11d52b1714ba
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:59:27.379953+00:00
-- url     : https://prove2.me/theorems/72616323-6236-52df-925e-7d89f7938b7d
-- title:
--   P2 M Global Theory Companion Theory LTPer pow nat Degree eq zero of eval  11d52b1714ba: P2 M Global Theory Companion Theory LTPer pow nat Degree eq zero of eval  11d52b1714ba
-- statement:
--   The P2 M Global Theory Companion Theory LTPer pow nat Degree eq zero of eval  11d52b1714ba construction uses the P2 M Global Theory Companion Theory LTPer pow nat Degree eq zero of eval  11d52b1714ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TchNeMulOfPowEq.lean#L28-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TchNeMulOfPowEq.lean#L28-L49

import Mathlib
import Definitions.hex_2e.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WBMemLatS
import Definitions.hex_ab.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TchNeMulOfPowEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer

theorem P2M_GlobalTheory_CompanionTheory_LTPer_pow_natDegree_eq_zero_of_eval__11d52b1714ba {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
    (f : A →+* B) (hf : Function.Injective f) (c : A →+* R) (P : Polynomial A) (hP : P.Monic)
    (e : B) (he : P.eval₂ f e = 0) (n v : A) (hn : c n = 0) (hv : f n * e = f v) :
    c v ^ P.natDegree = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«LTPer».«pow_natDegree_eq_zero_of_eval₂» := P2M_GlobalTheory_CompanionTheory_LTPer_pow_natDegree_eq_zero_of_eval__11d52b1714ba
