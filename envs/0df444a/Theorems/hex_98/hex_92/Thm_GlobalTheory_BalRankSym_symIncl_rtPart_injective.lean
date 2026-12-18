-- Prove2me | Theorems.hex_98.hex_92.Thm_GlobalTheory_BalRankSym_symIncl_rtPart_injective
-- name    : GlobalTheory.BalRankSym.symIncl_rtPart_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T01:32:44.357296+00:00
-- url     : https://prove2.me/theorems/98929dc6-8881-5d88-9bd3-6c2c6f1e7638
-- title:
--   Bal Rank Sym: sym Incl rt Part injective
-- statement:
--   The Bal Rank Sym construction uses the sym Incl rt Part injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoMulFinrankBalancedSymmIntBilinForms.lean#L153-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoMulFinrankBalancedSymmIntBilinForms.lean#L153-L180

import Mathlib
import Definitions.hex_9a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBalBil
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_c7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulFinrankBalancedSymmIntBilinForms
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PolFan
noncomputable section
open GlobalTheory GlobalTheory.BalRankSym
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (X : Type) [AddCommGroup X] [Module (𝓞 E) X]
variable {H X}

theorem GlobalTheory.BalRankSym.symIncl_rtPart_injective :
    Function.Injective (LinearMap.coprod (symIncl H X) (rtPart H X)) := by sorry
