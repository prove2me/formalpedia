-- Prove2me | Theorems.hex_9b.hex_64.Thm_GlobalTheory_T_formalGroupDetPowDepth_le_of_integralLogHom
-- name    : GlobalTheory.T.formalGroupDetPowDepth_le_of_integralLogHom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:00:04.125586+00:00
-- url     : https://prove2.me/theorems/9b648252-69b6-5deb-944d-87a2631770d8
-- title:
--   T: formal Group Det Pow Depth le of integral Log Hom
-- statement:
--   The T construction uses the formal Group Det Pow Depth le of integral Log Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupDetPowDepthLeOfIntegralLogHomStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupDetPowDepthLeOfIntegralLogHomStatement.lean#L6-L7

import Mathlib
import Definitions.hex_f2.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDetPowDepthLeOfIntegralLogHom
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqZeroIffV
import Definitions.hex_46.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDetPowDepthLeOfIntegralLogHomStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPowerSeries IsLocalRing ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes GlobalTheory.PrimePart
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.formalGroupDetPowDepth_le_of_integralLogHom : ∀ (C : Type) [Field C] [CharZero C] (v : AddValuation C (WithTop ℝ)), ∀ (i d d' k : ℕ) (G : LogFGL v d) (G' : LogFGL v d') (φ : Fin d' → MvPowerSeries (Fin d) C) (M : Matrix (Fin d') (Fin d) C), IsIntHom G G' φ M → ∀ u : Fin i → Fin d → C, detDepth G u k ≤ detDepth G' (fun a => M.mulVec (u a)) k := by sorry
