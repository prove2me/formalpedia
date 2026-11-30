-- Prove2me | Theorems.hex_94.hex_f3.Thm_GlobalTheory_Published_moyPrasadJacquetIso_trivial
-- name    : GlobalTheory.Published.moyPrasadJacquetIso_trivial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:58:48.451072+00:00
-- url     : https://prove2.me/theorems/94f37708-04e0-578a-ad97-5507c5cf9d12
-- title:
--   Published: moy Prasad Jacquet Iso trivial
-- statement:
--   The Published construction uses the moy Prasad Jacquet Iso trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/MoyPrasadJacquetIsoTrivial.lean#L27-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/MoyPrasadJacquetIsoTrivial.lean#L27-L47

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_e7.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__MoyPrasadJacquetIsoTrivial_8a2e65f5b74627b5
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Published
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead

theorem GlobalTheory.Published.moyPrasadJacquetIso_trivial (k : Type) [Field k] [TopologicalSpace k] {n s : ℕ} {d : Fin s → ℕ}
    (e : (Σ a, Fin (d a)) ≃ Fin n) (H : Subgroup (GL (Fin n) k)) :
    IsAdmissible (Representation.trivial ℂ (GL (Fin n) k) ℂ) ∧
    fixed (Representation.trivial ℂ (GL (Fin n) k) ℂ) H = ⊤ ∧
    Set.BijOn (fun v : ℂ =>
        (Submodule.Quotient.mk v : Jacquet (Representation.trivial ℂ (GL (Fin n) k) ℂ) (unipRad k e)))
      (fixed (Representation.trivial ℂ (GL (Fin n) k) ℂ) H)
      (fixed (jacU e (Representation.trivial ℂ (GL (Fin n) k) ℂ)) (H.comap (leviEmb k e))) := by sorry
