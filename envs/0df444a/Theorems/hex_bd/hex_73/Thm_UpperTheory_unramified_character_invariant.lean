-- Prove2me | Theorems.hex_bd.hex_73.Thm_UpperTheory_unramified_character_invariant
-- name    : UpperTheory.unramified_character_invariant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:56:12.651113+00:00
-- url     : https://prove2.me/theorems/bd730d9b-71f0-5627-84f4-bb846d9ee40c
-- title:
--   Upper Theory: unramified character invariant
-- statement:
--   The Upper Theory construction uses the unramified character invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/UnramifiedCharacterInvariant.lean#L72-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/UnramifiedCharacterInvariant.lean#L72-L133

import Mathlib
import Definitions.hex_c6.hex_4a.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ArchSz
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Definitions.hex_da.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlLatCongMove
import Definitions.hex_f0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralDetCharInvertibleMatrixBallMemSubfield
import Definitions.hex_51.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialFourierSumInverseOfLatticeDepth
import Definitions.hex_d8.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SumRightInverse
import Definitions.hex_fe.hex_a9.Def_Development_AutomorphicArithmetic_DivisorFrames_UnramifiedCharacterInvariant
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SplitWeil ValuativeRel GlobalTheory.ConjSize
open scoped Pointwise

theorem UpperTheory.unramified_character_invariant :
    ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] {A : Type} [Fintype A] [DecidableEq A] {K : Type} [Field K] (ι τ : K →+* ℂ) {J : Subgroup (GL A k)}, IsOpen (J : Set (GL A k)) → J ≤ GlobalTheory.SplitWeil.KO k A → ∀ (ν : kˣ →* ℂˣ) {ϖ : kˣ} {e : ℕ}, IsUnif ϖ → CondLE ϖ e ν → (∀ u, Un ι τ (ν u : ℂ)) → (∀ u : kˣ, apow u (1 / 2) ∈ Set.range ι) → ∀ (n : ℕ) (x : Matrix A A k), (∀ i j, valuation k (x i j) ≤ 1) → (∀ y : Matrix A A k, (∀ i j, valuation k (y i j - x i j) ≤ valuation k ((ϖ ^ e : kˣ) : k)) → y.det ≠ 0) → Sz ι τ (∫ g in {g : GL A k | ∀ i j, valuation k (g.val i j - x i j) ≤ valuation k ((ϖ ^ e : kˣ) : k)}, (ν (gdet g) : ℂ) * apow (gdet g) ((n : ℂ) / 2) ∂(haarVol J)) ((haarVol J).real (GlobalTheory.SplitWeil.KO k A : Set (GL A k))) := by sorry
