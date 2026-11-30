-- Prove2me | Theorems.hex_93.hex_93.Thm_Formalism_MainNotions_LatticeVariant_IdxM_of
-- name    : Formalism.MainNotions.LatticeVariant.IdxM_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T20:16:16.731257+00:00
-- url     : https://prove2.me/theorems/93930f67-46c3-5b23-b023-6f2803df3e81
-- title:
--   Lattice Variant: Idx M of
-- statement:
--   The Lattice Variant construction uses the Idx M of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L146-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L146-L161

import Mathlib
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_38.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWHeckeDetFactors
import Definitions.hex_c8.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleySignature
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvectorBis
import Definitions.hex_1a.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMonicRoot
import Definitions.hex_8c.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_LinearIndependentSmulOfNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeVariant
open Formalism.IrreducibleCountingLemmas.TW
open Formalism.MainNotions.IntegralHeckeForms (IsLatIn)
open scoped TensorProduct
variable {D : Formalism.BasicNotions.D7} {N : Formalism.BasicNotions.NData D.R D.host D.what₂}
  {X : Formalism.BasicNotions.NTw D.R D.host D.what₂ D.LL0 N} {Y : Formalism.BasicNotions.NExp D.R D.host D.what₂ D.LL0 N X}

theorem Formalism.MainNotions.LatticeVariant.IdxM_of {i : X.Tw} {F : RFam Y i} {j : ℕ} {b : Bool} (hR : RHyp Y i F j b) {k : ℕ}
    {Q : Finset (Formalism.BasicNotions.PlE D.host)} {ψ : Formalism.ConjugateSelfDual.G D.host.E N.Om →* (X.Ok i k)ˣ} {e : ℝ}
    (hlat : IsLatIn (F.ThPsi j b k Q ψ) (F.VKk j b k))
    (h : Formalism.MainNotions.IntegralHeckeForms.sIdx (X.l i) ((F.B j b).baseChange (X.Ok i k)) (F.ThPsi j b k Q ψ) ≤
      Formalism.MainNotions.IntegralHeckeForms.sIdx (X.l i) (F.B j b) (F.Th j b) + e) :
    IdxM Y i F j b k Q ψ e := by sorry
