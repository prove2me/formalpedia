-- Prove2me | Theorems.hex_a5.hex_76.Thm_GlobalTheory_CompanionTheory_KFin_AE_isLat_latLoc_std
-- name    : GlobalTheory.CompanionTheory.KFin.AE.isLat_latLoc_std
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:34:05.82562+00:00
-- url     : https://prove2.me/theorems/a5762ac6-cfa4-58b2-a766-4c1c4a6f31ef
-- title:
--   AE: is Lat lat Loc std
-- statement:
--   The AE construction uses the is Lat lat Loc std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeMaxEvenAlmostAll.lean#L80-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeMaxEvenAlmostAll.lean#L80-L98

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_5e.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeMaxEvenAlmostAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.AE
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)}

theorem GlobalTheory.CompanionTheory.KFin.AE.isLat_latLoc_std : IsLat (intLoc F E v) (latLoc F (stdLattice E n) v) := by sorry
