-- Prove2me | Theorems.hex_62.hex_08.Thm_GlobalTheory_CompanionTheory_FrameCasimir_sum_embeddings
-- name    : GlobalTheory.CompanionTheory.FrameCasimir.sum_embeddings
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:36:50.257594+00:00
-- url     : https://prove2.me/theorems/62084586-51aa-5872-972c-6f329bf7a4a6
-- title:
--   Frame Casimir: sum embeddings
-- statement:
--   The Frame Casimir construction uses the sum embeddings property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapSingleAtEmb.lean#L11-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapSingleAtEmb.lean#L11-L34

import Mathlib
import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_da.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapSingleAtEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL PositivityTheory.Rg.Cz
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FrameCasimir

theorem GlobalTheory.CompanionTheory.FrameCasimir.sum_embeddings {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : Type} [AddCommMonoid N]
    (f : (E →+* ℂ) → N) :
    ∑ τ, f τ = ∑ v : InfinitePlace E, (f v.embedding + f (ComplexEmbedding.conjugate v.embedding)) := by sorry
