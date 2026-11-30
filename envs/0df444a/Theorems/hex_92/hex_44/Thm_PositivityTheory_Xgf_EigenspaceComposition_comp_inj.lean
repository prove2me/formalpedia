-- Prove2me | Theorems.hex_92.hex_44.Thm_PositivityTheory_Xgf_EigenspaceComposition_comp_inj
-- name    : PositivityTheory.Xgf.EigenspaceComposition.comp_inj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:37:36.491563+00:00
-- url     : https://prove2.me/theorems/924427ea-62f0-54a4-bb3a-55bc05d67a09
-- title:
--   Eigenspace Composition: comp inj
-- statement:
--   The Eigenspace Composition construction uses the comp inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/FrameBCLin.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/FrameBCLin.lean#L18-L19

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

theorem PositivityTheory.Xgf.EigenspaceComposition.comp_inj : Function.Injective fun w : Fin N → F => f ∘ w := by sorry
