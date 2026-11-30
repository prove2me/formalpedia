-- Prove2me | Theorems.hex_c9.hex_6f.Thm_PositivityTheory_Xgf_EigenspaceComposition_comp_add
-- name    : PositivityTheory.Xgf.EigenspaceComposition.comp_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:38:09.054521+00:00
-- url     : https://prove2.me/theorems/c96f8a67-0d6e-4a81-9c05-c4da24f2da62
-- title:
--   Eigenspace Composition: comp add
-- statement:
--   The Eigenspace Composition construction uses the comp add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/FrameBCLin.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/FrameBCLin.lean#L21-L21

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

theorem PositivityTheory.Xgf.EigenspaceComposition.comp_add (w w' : Fin N → F) : f ∘ (w + w') = f ∘ w + f ∘ w' := by sorry
