-- Prove2me | Theorems.hex_61.hex_6d.Thm_CompanionTheory_SWFin_finVol
-- name    : CompanionTheory.SWFin.finVol
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T14:41:43.570576+00:00
-- url     : https://prove2.me/theorems/616d82c7-fcf4-5ad5-8a8f-67e26b55f19f
-- title:
--   SWFin: fin Vol
-- statement:
--   The SWFin construction uses the fin Vol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SiegelWeilFiniteness/SiegelWeilOfFormula.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SiegelWeilFiniteness/SiegelWeilOfFormula.lean#L8-L10

import Definitions.hex_bd.hex_04.Def_CompanionTheory_AutomorphicTheory_SiegelWeilFiniteness_AdelicCovolumeFinite
import Definitions.hex_0e.hex_70.Def_CompanionTheory_AutomorphicTheory_SiegelWeilFiniteness_Bridge
import Definitions.hex_12.hex_51.Def_CompanionTheory_AutomorphicTheory_SiegelWeilFiniteness_SiegelWeilOfFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.SWFin
open HeckeCharacterZeroLocus.SiegelWeilU

theorem CompanionTheory.SWFin.finVol (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (hσ : IsCMExt F E σ) (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (hJ : IsHermND σ J) : FinVol F E σ M J := by sorry
