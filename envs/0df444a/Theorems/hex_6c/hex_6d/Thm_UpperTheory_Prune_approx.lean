-- Prove2me | Theorems.hex_6c.hex_6d.Thm_UpperTheory_Prune_approx
-- name    : UpperTheory.Prune.approx
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:28:33.824985+00:00
-- url     : https://prove2.me/theorems/6c6d2806-ce62-594f-be73-1ff36dc55d18
-- title:
--   Prune: approx
-- statement:
--   The Prune construction uses the approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/BlochKatoExtensions/FundamentalExactSequenceContinuityAllTheories.lean#L42-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/BlochKatoExtensions/FundamentalExactSequenceContinuityAllTheories.lean#L42-L86

import Mathlib
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_87.hex_2e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SimpLemmas
import Definitions.hex_41.hex_c4.Def_Development_AutomorphicArithmetic_BlochKatoExtensions_FundamentalExactSequenceContinuityAllTheories
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S.Loc
open UpperTheory UpperTheory.Prune
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E}
  {p : HeightOneSpectrum (𝓞 F)}

theorem UpperTheory.Prune.approx (A : ∀ p : HeightOneSpectrum (𝓞 F), LocAt F E sig p) (U : ∀ p, AddSubgroup (A p).Ep)
    (hU : ∀ p, IsOpen (U p : Set (A p).Ep)) (hf : {p | (U p : Set (A p).Ep) ≠ ((A p).O : Set (A p).Ep)}.Finite)
    (x : ∀ p, (A p).Ep) (hx : {p | x p ∉ (A p).O}.Finite) : ∃ t : E, ∀ p, (A p).ιE t - x p ∈ U p := by sorry
