-- Prove2me | Theorems.hex_92.hex_71.Thm_GlobalTheory_WildUnipotent_main
-- name    : GlobalTheory.WildUnipotent.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:40:47.163897+00:00
-- url     : https://prove2.me/theorems/9271e46b-4b27-543a-b0b2-37e3fa566620
-- title:
--   Wild Unipotent: main
-- statement:
--   The Wild Unipotent construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowSubOneEq.lean#L80-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowSubOneEq.lean#L80-L90

import Mathlib
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_f6.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildEqOneOfCharpolyUnipotentModL
import Definitions.hex_57.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildInertiaKilledByAdditiveLocallyConstant
import Definitions.hex_90.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowSubOneEq
import Theorems.hex_8a.hex_d7.Thm_GlobalTheory_RootsOfUnityInjectiveInertiaEigenvalues_main
import Theorems.hex_93.hex_a2.Thm_GlobalTheory_WildAdditive_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open GlobalTheory GlobalTheory.WildUnipotent

theorem GlobalTheory.WildUnipotent.main : ∀ (D : D7) (i : D.nd.Loc) (n : ℕ) (r : GE D.nd →* GL (Fin n) (D.nd.O i)), Continuous (fun g => ((r g : GL (Fin n) (D.nd.O i)) : Matrix (Fin n) (Fin n) (D.nd.O i))) → ∀ v : HeightOneSpectrum (𝓞 D.host.E), v ∉ placesOver D.host.E (D.nd.l i) → ∀ σ ∈ wildSet D.nd (D.nd.plOm.1 v), ((r σ : GL (Fin n) (D.nd.O i)) : Matrix (Fin n) (Fin n) (D.nd.O i)).charpoly = (Polynomial.X - 1) ^ n → r σ = 1 := by sorry
