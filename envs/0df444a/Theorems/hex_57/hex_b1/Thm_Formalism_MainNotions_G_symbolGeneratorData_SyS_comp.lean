-- Prove2me | Theorems.hex_57.hex_b1.Thm_Formalism_MainNotions_G_symbolGeneratorData_SyS_comp
-- name    : Formalism.MainNotions.G.symbolGeneratorData.SyS_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:55:52.375869+00:00
-- url     : https://prove2.me/theorems/57b12e5b-50cf-5dd4-9f01-79fe01fe460b
-- title:
--   symbol Generator Data: Sy S comp
-- statement:
--   The symbol Generator Data construction uses the Sy S comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/FixedSymbolFactorIntegral.lean#L68-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/FixedSymbolFactorIntegral.lean#L68-L86

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_ce.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_FixedSymbolFactorIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.MainNotions.G.symbolGeneratorData.SyS_comp {H0 : PP} (hH0 : IsWeightedHomogeneous (normalVariableWeight n' k r) H0 0) {Z : PP} (hZ : Z ∈ SyS w Fr Q g) (o : ℕ) :
    ∃ W ∈ AddSubmonoid.closure (bc_agen w Fr Q g o 0),
      C (algebraMap O (KK O) (w ^ o)) * weightedHomogeneousComponent (normalVariableWeight n' k r) o (Z * H0) = W * H0 := by sorry
