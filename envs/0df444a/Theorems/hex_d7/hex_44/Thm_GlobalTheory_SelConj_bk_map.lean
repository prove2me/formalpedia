-- Prove2me | Theorems.hex_d7.hex_44.Thm_GlobalTheory_SelConj_bk_map
-- name    : GlobalTheory.SelConj.bk_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:03:45.581797+00:00
-- url     : https://prove2.me/theorems/d744d49e-b08d-47b1-9a43-1e1151b7b9d5
-- title:
--   Sel Conj: bk map
-- statement:
--   The Sel Conj construction uses the bk map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SelGLengthConj.lean#L155-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SelGLengthConj.lean#L155-L183

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_37.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelGLengthConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SelConj
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations ReciprocityTheory.Gal TensorProduct
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : LocBridge l E Ω Gw O) [IsDomain O]
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.SelConj.bk_map (P : LocPrime l) {k : ℕ} (rho rho' : Representation O ↥Gw (KOG O k))
    (M M' : ↥Gw →* Matrix (Fin k) (Fin k) O) (U : Matrix (Fin k) (Fin k) O)
    (h : ∀ g, M' g * U = U * M g) (hu : Continuous (qMat (FractionRing O) U))
    (he : ∀ g m, qMat (FractionRing O) U (rho g m) = rho' g (qMat (FractionRing O) U m))
    (x : H1 rho) (hx : x ∈ Br.bkG Bw P rho M) :
    mapH1 rho rho' (qMat (FractionRing O) U) hu he x ∈ Br.bkG Bw P rho' M' := by sorry
