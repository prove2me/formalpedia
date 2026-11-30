-- Prove2me | Theorems.hex_c1.hex_0d.Thm_Formalism_MainNotions_LeviCoordinates_covolume_independent_of_fundamental_domain
-- name    : Formalism.MainNotions.LeviCoordinates.covolume_independent_of_fundamental_domain
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:04:48.666176+00:00
-- url     : https://prove2.me/theorems/c10dd479-e916-5f78-b903-6a6de8b78bf2
-- title:
--   Levi Coordinates: covolume independent of fundamental domain
-- statement:
--   The Levi Coordinates construction uses the covolume independent of fundamental domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CovolumeIndependentOfFundamentalDomain.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CovolumeIndependentOfFundamentalDomain.lean#L52-L55

import Definitions.hex_44.hex_24.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelConditionsIffWithoutRegularRep
import Definitions.hex_c7.hex_85.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CovolumeIndependentOfFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set Topology
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.covolume_independent_of_fundamental_domain (I : AutInst) (μf : Measure I.Gf) [SigmaFinite μf] [μf.IsMulLeftInvariant] (fund fund' : Set I.GA)
    (h : I.IsFundDom (I.muA μf) fund) (h' : I.IsFundDom (I.muA μf) fund') : I.muA μf fund = I.muA μf fund' := by sorry
