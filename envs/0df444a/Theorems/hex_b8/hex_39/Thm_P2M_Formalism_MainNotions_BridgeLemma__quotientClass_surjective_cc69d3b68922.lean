-- Prove2me | Theorems.hex_b8.hex_39.Thm_P2M_Formalism_MainNotions_BridgeLemma__quotientClass_surjective_cc69d3b68922
-- name    : P2M_Formalism_MainNotions_BridgeLemma__quotientClass_surjective_cc69d3b68922
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:00:44.390567+00:00
-- url     : https://prove2.me/theorems/b839704b-da9d-5e44-80f7-6c6c2970e01e
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  quotient Class surjective cc69d3b68922: P2 M Formalism Main Notions Bridge Lemma  quotient Class surjective cc69d3b68922
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  quotient Class surjective cc69d3b68922 construction uses the P2 M Formalism Main Notions Bridge Lemma  quotient Class surjective cc69d3b68922 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FlagStabilizerMemIsotropic.lean#L51-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FlagStabilizerMemIsotropic.lean#L51-L57

import Definitions.hex_67.hex_80.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LatticeClassesOfLiftTransitivity
import Definitions.hex_a7.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FlagStabilizerMemIsotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence.LatticeLiftIndependence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (u : D.what₂.Word) (hT : Tu D u ≠ 0) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (he : F0.e = D.sp.hypE) (hz : F0.z = D.zmOf u)
include hT hz

theorem P2M_Formalism_MainNotions_BridgeLemma__quotientClass_surjective_cc69d3b68922 (q : WbQ D F0) : ∃ w c, q = quotientClass D u F0 he w c := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«quotientClass_surjective» := P2M_Formalism_MainNotions_BridgeLemma__quotientClass_surjective_cc69d3b68922
