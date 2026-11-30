-- Prove2me | Theorems.hex_bc.hex_7e.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_algebraMap_mem_regAt__0aa7bd6ec4e7
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_algebraMap_mem_regAt__0aa7bd6ec4e7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:35:57.566215+00:00
-- url     : https://prove2.me/theorems/bc7e825b-db1b-539b-be13-a481f9200f70
-- title:
--   P2 M Global Theory Companion Theory Ar Flat algebra Map mem reg At  0aa7bd6ec4e7: P2 M Global Theory Companion Theory Ar Flat algebra Map mem reg At  0aa7bd6ec4e7
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat algebra Map mem reg At  0aa7bd6ec4e7 construction uses the P2 M Global Theory Companion Theory Ar Flat algebra Map mem reg At  0aa7bd6ec4e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RegularEverywhereIsIntegral.lean#L19-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RegularEverywhereIsIntegral.lean#L19-L36

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_72.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationCentreRegularUnitStatement
import Definitions.hex_db.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularEverywhereIsIntegral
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

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_algebraMap_mem_regAt__0aa7bd6ec4e7 {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
    {O : Type} [CommRing O] [Algebra O Ω] (s : X ⟶ Spec (CommRingCat.of O))
    (h : ξ ≫ s = Spec.map (CommRingCat.ofHom (algebraMap O Ω))) (p : Cpt ξ) (o : O) :
    algebraMap O Ω o ∈ regAt ξ p := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«algebraMap_mem_regAt'» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_algebraMap_mem_regAt__0aa7bd6ec4e7
