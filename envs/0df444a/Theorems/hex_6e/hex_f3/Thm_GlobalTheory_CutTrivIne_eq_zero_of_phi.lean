-- Prove2me | Theorems.hex_6e.hex_f3.Thm_GlobalTheory_CutTrivIne_eq_zero_of_phi
-- name    : GlobalTheory.CutTrivIne.eq_zero_of_phi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:25:46.06908+00:00
-- url     : https://prove2.me/theorems/6ef3d010-b0a9-57f5-8e7d-53b80f8da4ef
-- title:
--   Cut Triv Ine: eq zero of phi
-- statement:
--   The Cut Triv Ine construction uses the eq zero of phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ActDEqOfEqOne.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ActDEqOfEqOne.lean#L18-L28

import Mathlib
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_91.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActDEqOfEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Cut
open GlobalTheory GlobalTheory.CutTrivIne
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : LocBridge l E Ω Gw O) [IsDomain O]
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.CutTrivIne.eq_zero_of_phi (k : ℕ) (x : KOG O k) (hx : Br.phi Bw k x = 0) : x = 0 := by sorry
