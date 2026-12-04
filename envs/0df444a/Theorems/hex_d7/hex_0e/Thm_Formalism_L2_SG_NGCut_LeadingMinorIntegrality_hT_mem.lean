-- Prove2me | Theorems.hex_d7.hex_0e.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_hT_mem
-- name    : Formalism.L2.SG.NGCut.LeadingMinorIntegrality.hT_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:47:05.425676+00:00
-- url     : https://prove2.me/theorems/d70e4ca2-8f4f-5b12-99c1-6ac12b5bd903
-- title:
--   Leading Minor Integrality: h T mem
-- statement:
--   The Leading Minor Integrality construction uses the h T mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LeadingMinorIntegrality.lean#L96-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LeadingMinorIntegrality.lean#L96-L125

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
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E

theorem Formalism.L2.SG.NGCut.LeadingMinorIntegrality.hT_mem {Λ : Submodule (𝓞 D.host.E) (VS D).V} (hun : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ) (m n : ℕ)
    (v v' : (VS D).V) (hv : ∀ x ∈ (((dI D ^ m : Ideal (𝓞 D.host.E)) : FI))⁻¹, x • v ∈ Λ)
    (hv' : ∀ y ∈ (((dI D ^ n : Ideal (𝓞 D.host.E)) : FI))⁻¹, y • v' ∈ Λ) :
    ∃ o ∈ dI D ^ (m + n), (o : D.host.E) = (VS D).hT v v' := by sorry
