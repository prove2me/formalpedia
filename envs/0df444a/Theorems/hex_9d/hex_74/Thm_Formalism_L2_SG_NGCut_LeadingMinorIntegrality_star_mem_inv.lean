-- Prove2me | Theorems.hex_9d.hex_74.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_star_mem_inv
-- name    : Formalism.L2.SG.NGCut.LeadingMinorIntegrality.star_mem_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:57:55.20648+00:00
-- url     : https://prove2.me/theorems/9d74b912-a8e5-580a-98d8-c3f3a7c5ae95
-- title:
--   Leading Minor Integrality: star mem inv
-- statement:
--   The Leading Minor Integrality construction uses the star mem inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LeadingMinorIntegrality.lean#L77-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LeadingMinorIntegrality.lean#L77-L86

import Mathlib
import Definitions.hex_13.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BlockEndMinorsOfCell
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_02.hex_13.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscriminantRealSubfield
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.LeadingMinorIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.SG.NGCut.LeadingMinorIntegrality.star_mem_inv (n : ℕ) {x : D.host.E}
    (hx : x ∈ (((dI D ^ n : Ideal (𝓞 D.host.E)) : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E))⁻¹) :
    star x ∈ (((dI D ^ n : Ideal (𝓞 D.host.E)) : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E))⁻¹ := by sorry
