-- Prove2me | Theorems.hex_8b.hex_f9.Thm_GlobalTheory_SplitInterDet_mulVec_splitIncl
-- name    : GlobalTheory.SplitInterDet.mulVec_splitIncl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:15:03.805576+00:00
-- url     : https://prove2.me/theorems/8bf94485-c78e-5cf3-96a5-a88d3c72d6fb
-- title:
--   Split Inter Det: mul Vec split Incl
-- statement:
--   The Split Inter Det construction uses the mul Vec split Incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DoublingNormDetSplitPlaceLatticeIntersection.lean#L125-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DoublingNormDetSplitPlaceLatticeIntersection.lean#L125-L131

import Mathlib
import Definitions.hex_c8.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_GraphHeightLattice
import Definitions.hex_6d.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DoublingNormDetSplitPlaceLatticeIntersection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitInterDet
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.GraphHeightLattice
open Formalism.UG (GLint bc)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)}

theorem GlobalTheory.SplitInterDet.mulVec_splitIncl (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) (M : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))
    (u : Fin n → Fv F v) : M *ᵥ splitIncl h τ u = splitIncl h τ (M.map (splitProj τ) *ᵥ u) := by sorry
