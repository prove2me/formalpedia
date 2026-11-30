-- Prove2me | Theorems.hex_d3.hex_85.Thm_Formalism_MainNotions_G_symbolGeneratorData_SyS_of_Sy
-- name    : Formalism.MainNotions.G.symbolGeneratorData.SyS_of_Sy
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:55:06.252447+00:00
-- url     : https://prove2.me/theorems/d385e5d2-4f0f-49c8-a81e-74c8168796fa
-- title:
--   symbol Generator Data: Sy S of Sy
-- statement:
--   The symbol Generator Data construction uses the Sy S of Sy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/FixedSymbolFactorIntegral.lean#L47-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/FixedSymbolFactorIntegral.lean#L47-L47

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_ce.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_FixedSymbolFactorIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  (w : O) (Fr : Frames n' r) (Q : ℕ) (g : Matrix (Fin k) (Fin k) (WF p n'))
local notation "PP" => MvPolynomial (TV n' k) (KK O)
variable {w Fr Q g}

theorem Formalism.MainNotions.G.symbolGeneratorData.SyS_of_Sy {o : ℕ} {P : PP} (h : Sy w Fr Q g o P) : P ∈ SyS w Fr Q g := by sorry
