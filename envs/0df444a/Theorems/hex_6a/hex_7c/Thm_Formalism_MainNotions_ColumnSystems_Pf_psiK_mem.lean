-- Prove2me | Theorems.hex_6a.hex_7c.Thm_Formalism_MainNotions_ColumnSystems_Pf_psiK_mem
-- name    : Formalism.MainNotions.ColumnSystems.Pf.psiK_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:56:52.374961+00:00
-- url     : https://prove2.me/theorems/6a7c6f30-ca2b-5b37-aeff-637efdf360de
-- title:
--   Pf: psi K mem
-- statement:
--   The Pf construction uses the psi K mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CardEqChainSum.lean#L234-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CardEqChainSum.lean#L234-L239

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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r]

theorem Formalism.MainNotions.ColumnSystems.Pf.psiK_mem [CharZero (KK O)] (LL : ChainLetters N) (hrange : Submodule.span O (Set.range (psiR (r := r) O LL)) = Pol O r LL.deg)
    (x : Tx r LL) : psiR O LL x ∈ Pol O r LL.deg ∧ psiR (KK O) LL x ∈ Pol (KK O) r LL.deg := by sorry
