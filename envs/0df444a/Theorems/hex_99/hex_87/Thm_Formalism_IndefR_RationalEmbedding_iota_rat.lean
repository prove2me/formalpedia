-- Prove2me | Theorems.hex_99.hex_87.Thm_Formalism_IndefR_RationalEmbedding_iota_rat
-- name    : Formalism.IndefR.RationalEmbedding.iota_rat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:15:57.14038+00:00
-- url     : https://prove2.me/theorems/9987088e-13f0-59eb-833b-b87076761d50
-- title:
--   Rational Embedding: iota rat
-- statement:
--   The Rational Embedding construction uses the iota rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RationalEmbedding.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RationalEmbedding.lean#L23-L31

import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_dc.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InstExists
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism Formalism.IndefR Formalism.IndefR.RationalEmbedding
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem Formalism.IndefR.RationalEmbedding.iota_rat (g : GA D (D.sp.Y 0)) : g ∈ GQ (D.sp.Y 0) ↔ iota D g ∈ (inst D).GFset := by sorry
