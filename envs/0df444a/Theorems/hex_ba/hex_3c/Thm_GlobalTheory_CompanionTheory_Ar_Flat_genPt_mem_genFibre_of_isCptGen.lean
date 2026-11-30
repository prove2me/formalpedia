-- Prove2me | Theorems.hex_ba.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_genPt_mem_genFibre_of_isCptGen
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.genPt_mem_genFibre_of_isCptGen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:34:54.233495+00:00
-- url     : https://prove2.me/theorems/ba3c19a9-fc87-4cde-8402-533fa01ed75f
-- title:
--   Flat: gen Pt mem gen Fibre of is Cpt Gen
-- statement:
--   The Flat construction uses the gen Pt mem gen Fibre of is Cpt Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LineLatticeGenericSections.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LineLatticeGenericSections.lean#L17-L22

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_e3.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularEverywhereIsIntegralStatement
import Definitions.hex_c0.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineLatticeGenericSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.genPt_mem_genFibre_of_isCptGen {X : Scheme.{0}} {Ω : Type} [Field Ω]
    {ξ : Spec (CommRingCat.of Ω) ⟶ X} (h : IsCptGen ξ) (O : Type) [CommRing O] [Algebra O Ω]
    (hi : Function.Injective (algebraMap O Ω)) :
    (⟨genPt ξ, specializes_refl _⟩ : Cpt ξ) ∈ genFibre O ξ := by sorry
