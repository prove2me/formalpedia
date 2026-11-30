-- Prove2me | Theorems.hex_60.hex_83.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_core_hyps
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bd_core_hyps
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:34:24.236152+00:00
-- url     : https://prove2.me/theorems/6083e658-9789-558e-8840-ac9f6e90fefa
-- title:
--   Witt Frame Localiser Orders: bd core hyps
-- statement:
--   The Witt Frame Localiser Orders construction uses the bd core hyps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1914-L1925
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1914-L1925

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bd_core_hyps {n' : ℕ} (TT : Finset (Fin n')) (r : ℕ) (de h x : ℝ) (h3 : 3 * goodG' r de h x ≤ n') :
    (orbitSmallMultiplicity r h x + 1) * ((6 * r + 1) * goodU de) ≤ n' ∧
      (orbitSmallMultiplicity r h x + 5) * ((6 * r + 1) * goodU de) ≤ goodG' r de h x ∧
      TT.map Fin.valEmbedding ⊆ Finset.range n' := by sorry
