-- Prove2me | Theorems.hex_4e.hex_4c.Thm_PositivityTheory_RgJS_UnitExponent_continuous_zc
-- name    : PositivityTheory.RgJS.UnitExponent.continuous_zc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:48:16.589833+00:00
-- url     : https://prove2.me/theorems/4e4c9d04-14f0-5468-804f-40fb4e3a1576
-- title:
--   Unit Exponent: continuous zc
-- statement:
--   The Unit Exponent construction uses the continuous zc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/AbsoluteCharacterNorms/UnitExponentHolds.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/AbsoluteCharacterNorms/UnitExponentHolds.lean#L29-L32

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_43.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_AbsoluteCharacterNorms_UnitExponentHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep Matrix
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.UnitExponent
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem PositivityTheory.RgJS.UnitExponent.continuous_zc : Continuous (zc E) := by sorry
