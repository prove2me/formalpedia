-- Prove2me | Theorems.hex_77.hex_f8.Thm_Formalism_MainNotions_StandardLattice_eqvFn_finrank
-- name    : Formalism.MainNotions.StandardLattice.eqvFn_finrank
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:01:02.914662+00:00
-- url     : https://prove2.me/theorems/77f880ab-17cb-509a-ac9d-08cbb2c7556d
-- title:
--   Standard Lattice: eqv Fn finrank
-- statement:
--   The Standard Lattice construction uses the eqv Fn finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/CountHypothesesIffText.lean#L10-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/CountHypothesesIffText.lean#L10-L88

import Definitions.hex_d2.hex_ec.Def_Formalism_SharpRestriction_GlobalSchurBounds_AdmittedWeylDimension
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_8c.hex_77.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CountHypothesesIffText
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset Formalism.MainNotions.S

theorem Formalism.MainNotions.StandardLattice.eqvFn_finrank {G : Type} [Group G] (Γ K : Subgroup G) (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (a : Γ →* Module.End ℂ V) (ψ : K →* ℂˣ) {ι : Type} [Fintype ι] (y : ι → G)
    (hy : Function.Bijective (fun c => (Quotient.mk'' (y c) : DoubleCoset.Quotient (Γ : Set G) (K : Set G))))
    (hs : ∀ c (γ : Γ) (κ : K), (γ : G) * y c = y c * κ → γ = 1) :
    Module.finrank ℂ (eqvFn Γ K V a ψ) = Nat.card ι * Module.finrank ℂ V := by sorry
