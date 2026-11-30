-- Prove2me | Theorems.hex_7b.hex_f8.Thm_Formalism_MainNotions_ColumnSystems_Pf_chain_of_path
-- name    : Formalism.MainNotions.ColumnSystems.Pf.chain_of_path
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:03:41.003599+00:00
-- url     : https://prove2.me/theorems/7bf81df8-5ad5-50a2-8441-e3851b22f2ad
-- title:
--   Pf: chain of path
-- statement:
--   The Pf construction uses the chain of path property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CardEqChainSum.lean#L66-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CardEqChainSum.lean#L66-L73

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_9c.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CardEqChainSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.PolBridge
variable {N r : ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.chain_of_path (LL : ChainLetters N) (P : PPath r N (⟨LL.vec⟩ : Letters (Fin N)) LL.deg) : IsChain LL P.mu := by sorry
