-- Prove2me | Theorems.hex_92.hex_c3.Thm_Formalism_MainNotions_RT_auxb_of_massRatio_of_genusMass_of_volTie
-- name    : Formalism.MainNotions.RT.auxb_of_massRatio_of_genusMass_of_volTie
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:20:26.008931+00:00
-- url     : https://prove2.me/theorems/92c31141-f610-5bba-9e63-31f72ea7b7f9
-- title:
--   RT: auxb of mass Ratio of genus Mass of vol Tie
-- statement:
--   The RT construction uses the auxb of mass Ratio of genus Mass of vol Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/MassRatioUnfoldedOfTheoremTwo.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/MassRatioUnfoldedOfTheoremTwo.lean#L58-L59

import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_d7.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PartFiveExplicitOfPropositions
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_c7.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_Lemmas
import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RT
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory

theorem Formalism.MainNotions.RT.auxb_of_massRatio_of_genusMass_of_volTie (D : D7) (hU : MassRatioUnderVolume D) (hv : GenusMassUnderVolume D) (hT : StandardLattice.VolTie D) : StandardLattice.MassRatio₂ D := by sorry
