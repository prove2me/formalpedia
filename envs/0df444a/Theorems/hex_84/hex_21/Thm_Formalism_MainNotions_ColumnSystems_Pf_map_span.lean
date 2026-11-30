-- Prove2me | Theorems.hex_84.hex_21.Thm_Formalism_MainNotions_ColumnSystems_Pf_map_span
-- name    : Formalism.MainNotions.ColumnSystems.Pf.map_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:56:48.817853+00:00
-- url     : https://prove2.me/theorems/84214d67-fd8a-5d59-9124-341ddf5a52f8
-- title:
--   Pf: map span
-- statement:
--   The Pf construction uses the map span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CardEqChainSum.lean#L320-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CardEqChainSum.lean#L320-L331

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_9c.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CardEqChainSum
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
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.PolBridge
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r]

theorem Formalism.MainNotions.ColumnSystems.Pf.map_span (LL : ChainLetters N) (s : Set (Tx r LL)) (G : MvPolynomial (Fin N × Fin r) O)
    (hG : G ∈ Submodule.span O (psiR O LL '' s)) :
    MvPolynomial.map (algebraMap O (KK O)) G ∈ Submodule.span (KK O) (psiR (KK O) LL '' s) := by sorry
