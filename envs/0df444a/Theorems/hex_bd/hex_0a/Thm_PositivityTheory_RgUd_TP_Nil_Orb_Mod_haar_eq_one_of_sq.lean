-- Prove2me | Theorems.hex_bd.hex_0a.Thm_PositivityTheory_RgUd_TP_Nil_Orb_Mod_haar_eq_one_of_sq
-- name    : PositivityTheory.RgUd.TP.Nil.Orb.Mod.haar_eq_one_of_sq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:31:55.318395+00:00
-- url     : https://prove2.me/theorems/bd0a4f97-bf27-417f-85c8-cef14ece9fff
-- title:
--   Mod: haar eq one of sq
-- statement:
--   The Mod construction uses the haar eq one of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/QuasiOrbits/ModulusSquares/HaarEqOneOfSq.lean#L93-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/QuasiOrbits/ModulusSquares/HaarEqOneOfSq.lean#L93-L96

import Definitions.hex_34.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_DetEqOfSurj
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_7f.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_ModulusSquares_HaarEqOneOfSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix Module ValuativeRel GroundTheory.Automorphic.GLnLocal
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Orb PositivityTheory.RgUd.TP.Nil.Orb.Mod
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil.Orb.BModbound
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem PositivityTheory.RgUd.TP.Nil.Orb.Mod.haar_eq_one_of_sq (u : kˣ) (hu : u ^ 2 = 1) : MeasureTheory.distribHaarChar k u = 1 := by sorry
