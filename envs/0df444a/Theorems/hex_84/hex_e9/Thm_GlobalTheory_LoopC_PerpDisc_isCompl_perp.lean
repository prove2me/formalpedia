-- Prove2me | Theorems.hex_84.hex_e9.Thm_GlobalTheory_LoopC_PerpDisc_isCompl_perp
-- name    : GlobalTheory.LoopC.PerpDisc.isCompl_perp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:49:22.653878+00:00
-- url     : https://prove2.me/theorems/84e91c29-543c-5b13-979c-3f578e02ed75
-- title:
--   Perp Disc: is Compl perp
-- statement:
--   The Perp Disc construction uses the is Compl perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PerpendicularRankIdealBound.lean#L113-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PerpendicularRankIdealBound.lean#L113-L142

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLatticeDiscriminantModuleCardDetSq
import Definitions.hex_fb.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanInfEq
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PerpendicularRankIdealBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.PerpDisc
variable {K : Type} [Field K] [NumberField K]
variable [StarRing K] {V : Type} [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
omit [NumberField K] [IsScalarTower (𝓞 K) K V]

theorem GlobalTheory.LoopC.PerpDisc.isCompl_perp (h : V →ₗ⋆[K] V →ₗ[K] K) (ha : ∀ x, h x x = 0 → x = 0) (P : Submodule (𝓞 K) V) :
    IsCompl (Submodule.span K (P : Set V)) (⨅ p ∈ P, LinearMap.ker (h p) : Submodule K V) := by sorry
