-- Prove2me | Theorems.hex_77.hex_13.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_finCompl
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.finCompl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:11:34.6653+00:00
-- url     : https://prove2.me/theorems/771313ab-dccd-478f-9ca1-bfd89db74044
-- title:
--   Annihilator Quotient Finite: fin Compl
-- statement:
--   The Annihilator Quotient Finite construction uses the fin Compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/FinCompl.lean#L72-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/FinCompl.lean#L72-L77

import Mathlib
import Definitions.hex_4a.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_FinCompl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.finCompl :
    ∀ (Λ M : Type) [CommRing Λ] [IsNoetherianRing Λ] (I : Ideal Λ) [IsAdicComplete I Λ] [AddCommGroup M] [Module Λ M] [Module.Finite Λ M], IsAdicComplete I M := by sorry
