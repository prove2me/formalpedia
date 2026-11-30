-- Prove2me | Theorems.hex_82.hex_84.Thm_Formalism_InvariantFactorPaths_PW_homAct_precomp
-- name    : Formalism.InvariantFactorPaths.PW.homAct_precomp
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:42:13.974201+00:00
-- url     : https://prove2.me/theorems/828496a2-6f07-4c2f-aacd-3c26357332ad
-- title:
--   PW: hom Act precomp
-- statement:
--   The PW construction uses the hom Act precomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/TraceIsometryWeights/SchurTraceProofs/HomRelationHolds.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/TraceIsometryWeights/SchurTraceProofs/HomRelationHolds.lean#L21-L26

import Definitions.hex_d5.hex_45.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_StatementA
import Definitions.hex_f5.hex_0b.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_SchurTraceProofs_HomRelationHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.PW
open Finset
variable {K V W ι : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [DecidableEq ι]

theorem Formalism.InvariantFactorPaths.PW.homAct_precomp {V' : Type} [AddCommGroup V'] [Module K V'] (EV : ι → ι → Module.End K V)
    (EV' : ι → ι → Module.End K V') (EW : ι → ι → Module.End K W) (ι' : V' →ₗ[K] V)
    (hι : ∀ a b x, ι' (EV' a b x) = EV a b (ι' x)) (a b : ι) (φ : V →ₗ[K] W) :
    (homAct EV EW a b φ) ∘ₗ ι' = homAct EV' EW a b (φ ∘ₗ ι') := by sorry
