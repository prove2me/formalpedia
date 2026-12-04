-- Prove2me | Theorems.hex_6e.hex_cc.Thm_Formalism_RepresentationBoundsCohomology_SF_sf_steps
-- name    : Formalism.RepresentationBoundsCohomology.SF.sf_steps
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:34:50.112588+00:00
-- url     : https://prove2.me/theorems/6ecc8f44-7219-59b1-9f15-d506932e6f91
-- title:
--   SF: sf steps
-- statement:
--   The SF construction uses the sf steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/GaloisTheoremThirdForms.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/GaloisTheoremThirdForms.lean#L9-L11

import Definitions.hex_27.hex_b5.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisTheoremWithGenerator
import Definitions.hex_cd.hex_0b.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_TheoremFiveArbitraryGroup
import Definitions.hex_93.hex_22.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisThirdWithGenerator
import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SF

theorem Formalism.RepresentationBoundsCohomology.SF.sf_steps : AllSplitF ∧ SplitAllF ∧ StatRealF ∧ StatReal2F ∧ StatRealWAF ∧ StatRealAll1F ∧ StatRealAll2F ∧
    StatRealAllWAF := by sorry
