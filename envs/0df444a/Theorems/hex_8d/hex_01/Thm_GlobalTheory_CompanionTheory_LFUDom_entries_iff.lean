-- Prove2me | Theorems.hex_8d.hex_01.Thm_GlobalTheory_CompanionTheory_LFUDom_entries_iff
-- name    : GlobalTheory.CompanionTheory.LFUDom.entries_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:50.033483+00:00
-- url     : https://prove2.me/theorems/8d01bc93-9f06-5597-a074-c06ba5873cdc
-- title:
--   LFUDom: entries iff
-- statement:
--   The LFUDom construction uses the entries iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalInnerProductSupport.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalInnerProductSupport.lean#L17-L27

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_a7.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalInnerProductSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFUDom
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.LFUDom.entries_iff (h : GL (Fin 2) F) (l : Fin 3 → ℤ) (x : Fin 2 → F) :
    (∀ i j, ((h : Matrix (Fin 2) (Fin 2) F) * Ad3.LFS.blk x *
        ((torusPow F 3 l : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)) i j ∈ 𝒪[F]) ↔
    (∀ a b, ((h * torusPow F 2 ![l 0, l 1] : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) a b ∈ 𝒪[F]) ∧
    ∀ i, (((torusPow F 2 ![l 2, l 2] * h : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ x) i ∈ 𝒪[F] := by sorry
