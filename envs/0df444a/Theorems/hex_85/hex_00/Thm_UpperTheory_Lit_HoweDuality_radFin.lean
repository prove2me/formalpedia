-- Prove2me | Theorems.hex_85.hex_00.Thm_UpperTheory_Lit_HoweDuality_radFin
-- name    : UpperTheory.Lit.HoweDuality.radFin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:12:13.300343+00:00
-- url     : https://prove2.me/theorems/8500960d-8a01-4bd5-8d6d-987dce585018
-- title:
--   Howe Duality: rad Fin
-- statement:
--   The Howe Duality construction uses the rad Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/HoweDuality/RadFin.lean#L12-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/HoweDuality/RadFin.lean#L12-L29

import Mathlib
import Definitions.hex_13.hex_16.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_FactorApply
import Definitions.hex_80.hex_e1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RadFinAdjoinStable
import Definitions.hex_60.hex_2c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_RadFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open UpperTheory.Lit.HoweDuality

theorem UpperTheory.Lit.HoweDuality.radFin :
    ∀ {M : Type} [AddCommGroup M] [Module ℂ M] (Op : Set (Module.End ℂ M)) (Rel K : Submodule ℂ M), Stable Op Rel → Stable Op K → Rad Op Rel K → RadFin Op Rel K := by sorry
