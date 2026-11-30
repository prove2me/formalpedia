-- Prove2me | Theorems.hex_7f.hex_d8.Thm_Formalism_MainNotions_LatticeVariant_exists_primitive_at
-- name    : Formalism.MainNotions.LatticeVariant.exists_primitive_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T20:23:37.544797+00:00
-- url     : https://prove2.me/theorems/7fd8726a-31aa-406e-962d-4d5051710548
-- title:
--   Lattice Variant: exists primitive at
-- statement:
--   The Lattice Variant construction uses the exists primitive at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L2269-L2349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L2269-L2349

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
open Polynomial

theorem Formalism.MainNotions.LatticeVariant.exists_primitive_at {R Ω : Type} (F : Type) [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
    [IsFractionRing R F] [Field Ω] [Algebra F Ω] [Algebra R Ω] [IsScalarTower R F Ω]
    [Algebra.IsAlgebraic F Ω] (P : Ideal R) [P.IsPrime] (x : Ω) :
    ∃ g : R[X], aeval x g = 0 ∧ ∃ j, g.coeff j ∉ P := by sorry
