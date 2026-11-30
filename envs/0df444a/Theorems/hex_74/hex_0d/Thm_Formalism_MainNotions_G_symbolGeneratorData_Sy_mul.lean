-- Prove2me | Theorems.hex_74.hex_0d.Thm_Formalism_MainNotions_G_symbolGeneratorData_Sy_mul
-- name    : Formalism.MainNotions.G.symbolGeneratorData.Sy_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:55:52.540648+00:00
-- url     : https://prove2.me/theorems/740d85b9-e1ea-5e9f-a5ba-13338919f53b
-- title:
--   symbol Generator Data: Sy mul
-- statement:
--   The symbol Generator Data construction uses the Sy mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/FixedSymbolFactorIntegral.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/FixedSymbolFactorIntegral.lean#L26-L33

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

theorem Formalism.MainNotions.G.symbolGeneratorData.Sy_mul {o1 o2 : ℕ} {P1 P2 : PP} (h1 : Sy w Fr Q g o1 P1) (h2 : Sy w Fr Q g o2 P2) :
    Sy w Fr Q g (o1 + o2) (P1 * P2) := by sorry
