-- Prove2me | Theorems.hex_c2.hex_4f.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_one_le_NGPt
-- name    : Formalism.L2.SG.NGCut.LeadingMinorIntegrality.one_le_NGPt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:47:50.200423+00:00
-- url     : https://prove2.me/theorems/c24fa3a5-bf9d-58ec-a881-685ebeff8f43
-- title:
--   Leading Minor Integrality: one le NGPt
-- statement:
--   The Leading Minor Integrality construction uses the one le NGPt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StepNormOneOfLeaves.lean#L248-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StepNormOneOfLeaves.lean#L248-L264

import Mathlib
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_32.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepNormOneOfLeaves
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BesselShellMomentBounds Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.L2.SG.RowsConc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.LeadingMinorIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.SG.NGCut.LeadingMinorIntegrality.one_le_NGPt (TT : ℕ) (γ : Formalism.FourierDecayAlt.PN.Pts D.host.E D.R.rS) (o : 𝓞 D.host.E)
    (ho : o ∈ dI D ^ (2 * D.R.rS * (D.R.rS + 1))) (hG : (o : D.host.E) = GPt TT γ) (h0 : GPt TT γ ≠ 0) :
    1 ≤ NGPt D.host.rdE TT γ := by sorry
