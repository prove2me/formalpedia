-- Prove2me | Theorems.hex_a0.hex_2e.Thm_GlobalTheory_Doubling_isCompact_levelAll
-- name    : GlobalTheory.Doubling.isCompact_levelAll
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:38:20.851369+00:00
-- url     : https://prove2.me/theorems/a02e94f8-3c20-5365-b951-e73d64040e78
-- title:
--   Doubling: is Compact level All
-- statement:
--   The Doubling construction uses the is Compact level All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsAHEqOfMemRatPts.lean#L527-L560
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsAHEqOfMemRatPts.lean#L527-L560

import Mathlib
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {m n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {Q : Matrix (Fin (n + n)) (Fin (n + n)) E}
variable (σ Q)
variable {σ Q} {L : Submodule (𝓞 E) (Fin n → E)} {a : GL (Fin n) (AF F ⊗[F] E)}

theorem GlobalTheory.Doubling.isCompact_levelAll (h : IsCMExt F E σ) (J : Matrix (Fin m) (Fin m) E) (L : Submodule (𝓞 E) (Fin m → E))
    [Submodule.IsLattice E L] (a : GL (Fin m) (AF F ⊗[F] E)) : IsCompact (levelAll σ J L a : Set (GAd σ J)) := by sorry
