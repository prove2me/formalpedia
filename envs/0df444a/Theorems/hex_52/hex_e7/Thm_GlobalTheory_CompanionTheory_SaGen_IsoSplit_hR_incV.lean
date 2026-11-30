-- Prove2me | Theorems.hex_52.hex_e7.Thm_GlobalTheory_CompanionTheory_SaGen_IsoSplit_hR_incV
-- name    : GlobalTheory.CompanionTheory.SaGen.IsoSplit.hR_incV
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:02:05.13843+00:00
-- url     : https://prove2.me/theorems/52e790b2-79f2-5648-b037-6c46f3c24a7b
-- title:
--   Iso Split: h R inc V
-- statement:
--   The Iso Split construction uses the h R inc V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsotropicOfSplitIdempotent.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsotropicOfSplitIdempotent.lean#L24-L30

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_65.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicOfSplitIdempotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.IsoSplit
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.SaGen.IsoSplit.hR_incV (K : Type) [CommRing K] [Algebra F K] (σ : E →ₐ[F] E) {M : ℕ}
    (J : Matrix (Fin M) (Fin M) E) (p q : Fin M → E) :
    hR K σ J (incV K p) (incV K q) = inclR K (hf σ J p q) := by sorry
