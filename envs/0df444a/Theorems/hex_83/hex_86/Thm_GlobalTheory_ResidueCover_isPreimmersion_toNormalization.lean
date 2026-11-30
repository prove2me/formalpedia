-- Prove2me | Theorems.hex_83.hex_86.Thm_GlobalTheory_ResidueCover_isPreimmersion_toNormalization
-- name    : GlobalTheory.ResidueCover.isPreimmersion_toNormalization
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:04:20.000924+00:00
-- url     : https://prove2.me/theorems/838678c6-c823-4252-8690-2ceab6feaed5
-- title:
--   Residue Cover: is Preimmersion to Normalization
-- statement:
--   The Residue Cover construction uses the is Preimmersion to Normalization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteNormalCoverResiduePoint.lean#L36-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteNormalCoverResiduePoint.lean#L36-L165

import Mathlib
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_1b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteNormalCoverResiduePoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ResidueCover

theorem GlobalTheory.ResidueCover.isPreimmersion_toNormalization {Z : Scheme.{0}} (z₀ : Z) {K : Type} [Field K]
    [Algebra (Z.residueField z₀) K] [Algebra.IsAlgebraic (Z.residueField z₀) K]
    (g : Spec (CommRingCat.of K) ⟶ Z) [QuasiCompact g] [QuasiSeparated g]
    (hg : g = Spec.map (Z.residue z₀ ≫ CommRingCat.ofHom (algebraMap (Z.residueField z₀) K)) ≫
      Z.fromSpecStalk z₀) : IsPreimmersion g.toNormalization := by sorry
