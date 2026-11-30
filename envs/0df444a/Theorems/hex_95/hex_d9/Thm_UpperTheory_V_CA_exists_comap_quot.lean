-- Prove2me | Theorems.hex_95.hex_d9.Thm_UpperTheory_V_CA_exists_comap_quot
-- name    : UpperTheory.V.CA.exists_comap_quot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:09:42.753157+00:00
-- url     : https://prove2.me/theorems/95d9c9ed-c6b4-5b61-b46e-8946fb005727
-- title:
--   CA: exists comap quot
-- statement:
--   The CA construction uses the exists comap quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/UQuot.lean#L34-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/UQuot.lean#L34-L72

import Definitions.hex_7e.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_FinDefs
import Definitions.hex_66.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DFactor
import Definitions.hex_dd.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DkerOfKills
import Definitions.hex_10.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DToDet
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_de.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGext
import Definitions.hex_2d.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_ExistsOpenNormalSubgroupKillsOfGroupDetLawIsCont
import Definitions.hex_16.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_UQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA
open UpperTheory UpperTheory.V UpperTheory.V.CA
variable {n : ℕ} {A G : Type} [CommRing A] [Group G]

theorem UpperTheory.V.CA.exists_comap_quot (D : GDet n A G) (H : Subgroup G) [H.Normal]
    (hD : ∀ h ∈ H, D.Kills (MonoidAlgebra.single h 1 - 1)) :
    ∃ D0 : GDet n A (G ⧸ H), D0.comap (QuotientGroup.mk' H) = D := by sorry
