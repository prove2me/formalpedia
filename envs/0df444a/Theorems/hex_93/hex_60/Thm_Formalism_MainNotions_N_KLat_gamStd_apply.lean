-- Prove2me | Theorems.hex_93.hex_60.Thm_Formalism_MainNotions_N_KLat_gamStd_apply
-- name    : Formalism.MainNotions.N.KLat.gamStd_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:36:08.825671+00:00
-- url     : https://prove2.me/theorems/9360a67f-caed-5d35-9ba0-d6e8658aafdd
-- title:
--   KLat: gam Std apply
-- statement:
--   The KLat construction uses the gam Std apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FgTopContinuousLinearMap.lean#L246-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FgTopContinuousLinearMap.lean#L246-L246

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLat
open Matrix
open Formalism.NG Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.FIN Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology ReciprocityTheory.Gal
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {n : Type} [Fintype n] [DecidableEq n]

theorem Formalism.MainNotions.N.KLat.gamStd_apply (t : n → O) (m : n → KO O) : gamStd t m = ∑ a, t a • m a := by sorry
