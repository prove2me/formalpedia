-- Prove2me | Theorems.hex_c0.hex_de.Thm_GroundTheory_Global_adelicChar_infinite
-- name    : GroundTheory.Global.adelicChar_infinite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:18:07.94698+00:00
-- url     : https://prove2.me/theorems/c0dee38b-4e21-4f9f-8f6a-629ddeaba982
-- title:
--   Global: adelic Char infinite
-- statement:
--   The Global construction uses the adelic Char infinite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicChar.lean#L314-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicChar.lean#L314-L317

import Mathlib
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_45.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InfiniteTraceAlgebraMap
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform nonZeroDivisors
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}

theorem GroundTheory.Global.adelicChar_infinite (x : InfiniteAdeleRing K) :
    adelicChar K ((x, 0) : InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K) =
      𝐞 (-infiniteTrace K x) := by sorry
