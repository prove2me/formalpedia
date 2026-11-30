-- Prove2me | Theorems.hex_89.hex_45.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_iotaX_int
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.iotaX_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:09:24.697811+00:00
-- url     : https://prove2.me/theorems/8945ebb6-dacc-5f15-9c10-fd399f0f1868
-- title:
--   Symmetric Form Blocks: iota X int
-- statement:
--   The Symmetric Form Blocks construction uses the iota X int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/PadicIntegersEmbeddingMapPrime.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/PadicIntegersEmbeddingMapPrime.lean#L73-L76

import Definitions.hex_e1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockBoundUniformiser
import Definitions.hex_6b.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PadicIntegersEmbeddingMapPrime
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open Formalism.MainNotions.G
variable (p : ℕ) [hp : Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.G.SymmetricFormBlocks.iotaX_int (X : flipOneThree.Inst) (x : ℤ_[X.p]) :
    ∃ y : X.O, iotaX X (x : ℚ_[X.p]) = algebraMap X.O (KK X.O) y := by sorry
