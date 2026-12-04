-- Prove2me | Theorems.hex_c9.hex_48.Thm_Formalism_L2_NTwTied_norm_ccK_places_subset_S0
-- name    : Formalism.L2.NTwTied.norm_ccK_places_subset_S0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:43:17.987874+00:00
-- url     : https://prove2.me/theorems/c948070a-354c-5cc7-9ff5-16671495653e
-- title:
--   NTw Tied: norm cc K places subset S0
-- statement:
--   The NTw Tied construction uses the norm cc K places subset S0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/WittCoreInclusionMulVecMemLatticeCompletionAtPla.lean#L361-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/WittCoreInclusionMulVecMemLatticeCompletionAtPla.lean#L361-L364

import Definitions.hex_57.hex_7a.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwDefs
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_52.hex_48.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedGal
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.TwC Polynomial
open scoped TensorProduct NNReal
open Formalism Formalism.L2

theorem Formalism.L2.NTwTied.norm_ccK_places_subset_S0 {D : D7} {F : TwFrame D} (T : NTwTied D F) (i : D.ntw.Tw) (p : ℕ) (hp : p.Prime)
    (hdvd : p ∣ Ideal.absNorm D.host.ccK) : placesOver D.host.E p ⊆ ↑(D.ntw.S0 i) := by sorry
