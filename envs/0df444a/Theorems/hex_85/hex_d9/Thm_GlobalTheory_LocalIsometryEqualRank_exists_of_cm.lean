-- Prove2me | Theorems.hex_85.hex_d9.Thm_GlobalTheory_LocalIsometryEqualRank_exists_of_cm
-- name    : GlobalTheory.LocalIsometryEqualRank.exists_of_cm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:47:02.251479+00:00
-- url     : https://prove2.me/theorems/85d917a7-be08-57d9-8ebc-986cd9232580
-- title:
--   Local Isometry Equal Rank: exists of cm
-- statement:
--   The Local Isometry Equal Rank construction uses the exists of cm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalIsometry.lean#L36-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalIsometry.lean#L36-L50

import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_08.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicUnitarySupportedAtFinitePlaceEqLocalUnitar
import Definitions.hex_bb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalMatrixDoubleCosetOfElementaryDivisors
import Definitions.hex_6a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField GlobalTheory.PlaceComp
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocalIsometryEqualRank
attribute [local instance] IsCMField.starRing

theorem GlobalTheory.LocalIsometryEqualRank.exists_of_cm {E : Type} [Field E] [NumberField E] [IsCMField E] (hc : CMData (maximalRealSubfield E) E)
    (V V' : HSpace E) (hr : V'.rank = V.rank) (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) :
    ∃ (φ : Matrix (Fin V'.rank) (Fin V.rank) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E))
      (ψ : Matrix (Fin V.rank) (Fin V'.rank) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)),
      φ * ψ = 1 ∧ ψ * φ = 1 ∧
      (Formalism.UG.cT (sigR (Fv (maximalRealSubfield E) v) hc.sig) φ * JR (Fv (maximalRealSubfield E) v) V'.gram :
        Matrix (Fin V.rank) (Fin V'.rank) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) * φ =
        JR (Fv (maximalRealSubfield E) v) V.gram ∧
      ∀ x, x ∈ GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.latLoc (F := maximalRealSubfield E) V v ↔
        φ.mulVec x ∈ GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.latLoc (F := maximalRealSubfield E) V' v := by sorry
