-- Prove2me | Theorems.hex_b4.hex_83.Thm_Formalism_RepresentationBoundsCohomology_SF_galois_theorem_primitive_data
-- name    : Formalism.RepresentationBoundsCohomology.SF.galois_theorem_primitive_data
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:28:32.248783+00:00
-- url     : https://prove2.me/theorems/b48364fb-03fc-5cd6-9b55-43464eff7ca6
-- title:
--   SF: galois theorem primitive data
-- statement:
--   The SF construction uses the galois theorem primitive data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/RealDisplayProofs/GaloisTheoremWithExtension.lean#L15-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/RealDisplayProofs/GaloisTheoremWithExtension.lean#L15-L52

import Definitions.hex_13.hex_f8.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_RealDisplayAllWAOf
import Definitions.hex_51.hex_ee.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_IdempotentRankOneAtPoint
import Definitions.hex_0c.hex_8d.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisTheoremWithExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SF
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.ringDataObjects
set_option maxHeartbeats 4000000

theorem Formalism.RepresentationBoundsCohomology.SF.galois_theorem_primitive_data : GaloisTheoremPrimitiveData := by sorry
