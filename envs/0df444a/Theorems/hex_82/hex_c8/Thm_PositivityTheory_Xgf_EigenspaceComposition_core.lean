-- Prove2me | Theorems.hex_82.hex_c8.Thm_PositivityTheory_Xgf_EigenspaceComposition_core
-- name    : PositivityTheory.Xgf.EigenspaceComposition.core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:24:22.446785+00:00
-- url     : https://prove2.me/theorems/82c8a355-5ac5-4725-856e-025e691c5944
-- title:
--   Eigenspace Composition: core
-- statement:
--   The Eigenspace Composition construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/FrameBCLin.lean#L152-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/FrameBCLin.lean#L152-L179

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_c4.hex_94.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_FrameBCLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.EigenspaceComposition
open GlobalTheory.CompanionTheory.Ar
variable {F F' : Type} [Field F] [Field F'] (f : F →+* F') {N : ℕ} {O : Type} [CommRing O]
  (ρ : O →+* Module.End F (Fin N → F)) (ρ' : O →+* Module.End F' (Fin N → F')) (τ : O →+* F)
variable {f ρ ρ' τ}

theorem PositivityTheory.Xgf.EigenspaceComposition.core (hρ : ∀ a u, ρ' a (f ∘ u) = f ∘ ρ a u) {n : ℕ} (u : Fin n → Fin N → F) :
    (LinearIndependent F u ∧ Submodule.span F (Set.range u) = eigSp ρ τ) ↔
      (LinearIndependent F' (fun k => f ∘ u k) ∧ Submodule.span F' (Set.range fun k => f ∘ u k) = eigSp ρ' (f.comp τ)) := by sorry
