-- Prove2me | Theorems.hex_81.hex_2c.Thm_PositivityTheory_Sph_sphSplit_geo
-- name    : PositivityTheory.Sph.sphSplit_geo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:59:57.374672+00:00
-- url     : https://prove2.me/theorems/812c1d14-d921-59f9-aacd-65d1c9bb45db
-- title:
--   Sph: sph Split geo
-- statement:
--   The Sph construction uses the sph Split geo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalSplitting/SphSplitGeo.lean#L97-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalSplitting/SphSplitGeo.lean#L97-L98

import Definitions.hex_44.hex_97.Def_Development_WeilBound_ThetaLifts_SphericalLattices_SphSplitOf
import Definitions.hex_b6.hex_e2.Def_Development_WeilBound_ThetaLifts_SphericalLattices_BelowIffRows
import Definitions.hex_7a.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KCoinvOfNarrow
import Definitions.hex_02.hex_ee.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinNarrowness_BernsteinClosure_RamifiedMultiplicityOne
import Definitions.hex_1f.hex_e5.Def_Development_WeilBound_ThetaLifts_SphericalSplitting_SphSplitGeo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK

theorem PositivityTheory.Sph.sphSplit_geo : SphSplit := by sorry
