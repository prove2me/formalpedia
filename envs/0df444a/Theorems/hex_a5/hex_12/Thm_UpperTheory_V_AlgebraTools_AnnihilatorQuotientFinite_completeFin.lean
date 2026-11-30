-- Prove2me | Theorems.hex_a5.hex_12.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_completeFin
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.completeFin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:35:34.593455+00:00
-- url     : https://prove2.me/theorems/a5120caf-c683-49af-a821-e6ffc446598d
-- title:
--   Annihilator Quotient Finite: complete Fin
-- statement:
--   The Annihilator Quotient Finite construction uses the complete Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/CompleteFin.lean#L6-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/CompleteFin.lean#L6-L29

import Mathlib
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
import Definitions.hex_50.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_CompleteFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.completeFin :
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R] [Module.Finite R M], IsAdicComplete I M := by sorry
