-- Prove2me | Theorems.hex_7e.hex_90.Thm_P2M_Formalism_MainNotions_LatticeVariant_sIdx_mono__3ce3cc6b6806
-- name    : P2M_Formalism_MainNotions_LatticeVariant_sIdx_mono__3ce3cc6b6806
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:32:23.243053+00:00
-- url     : https://prove2.me/theorems/7e90ee3d-7063-43d7-9831-e561ba0f042c
-- title:
--   P2 M Formalism Main Notions Lattice Variant s Idx mono  3ce3cc6b6806: P2 M Formalism Main Notions Lattice Variant s Idx mono  3ce3cc6b6806
-- statement:
--   The P2 M Formalism Main Notions Lattice Variant s Idx mono  3ce3cc6b6806 construction uses the P2 M Formalism Main Notions Lattice Variant s Idx mono  3ce3cc6b6806 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L2013-L2024
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L2013-L2024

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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism.MainNotions.IntegralHeckeForms (HkIdx hkO TwOK T3 IsLatIn sIdx specU)
open Formalism.MainNotions.BlochKatoReduction.Gen (psiAt nval SetHyp PsiOk partA partAT partC partD)
open scoped TensorProduct

theorem P2M_Formalism_MainNotions_LatticeVariant_sIdx_mono__3ce3cc6b6806 {R W : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [AddCommGroup W]
    [Module R W] (l : ℕ) {B0 Y T V : Submodule R W} (hB : IsLatIn B0 V) (hY : IsLatIn Y V)
    (hT : IsLatIn T V) (h : Y ≤ T) : sIdx l B0 T ≤ sIdx l B0 Y := by sorry

alias «Formalism».«MainNotions».«LatticeVariant».«sIdx_mono'» := P2M_Formalism_MainNotions_LatticeVariant_sIdx_mono__3ce3cc6b6806
