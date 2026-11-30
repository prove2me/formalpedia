-- Prove2me | Theorems.hex_a5.hex_51.Thm_PositivityTheory_KB_MomentRationality_RedGL_exists_finset_cosets
-- name    : PositivityTheory.KB.MomentRationality.RedGL.exists_finset_cosets
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:19:21.793828+00:00
-- url     : https://prove2.me/theorems/a551ad57-0b36-5d5c-ab8d-edde648407ce
-- title:
--   Red GL: exists finset cosets
-- statement:
--   The Red GL construction uses the exists finset cosets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/ExistsFinsetCosets.lean#L116-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/ExistsFinsetCosets.lean#L116-L153

import Definitions.hex_83.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_InstLCSL
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_0d.hex_82.Def_GroundTheory_AutomorphicForms_ReductionLocalVolume
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_f7.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_ExistsFinsetCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open NumberField NumberField.InfinitePlace Matrix UpperTheory.V.KT UpperTheory.V.KL GroundTheory.Automorphic
open scoped NumberField.AdeleRing
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.RedGL
variable {L : Type} [Field L] [NumberField L] {N : ℕ}

theorem PositivityTheory.KB.MomentRationality.RedGL.exists_finset_cosets {C : Set (AdelicGLn.FiniteAdelicGL L N)} (hC : IsCompact C) :
    ∃ R : Finset (GL (Fin N) L), ∀ γ : GL (Fin N) L,
      (AdelicGLn.prodEquiv L N (AdelicGLn.diagonal L N γ)).2 ∈ C →
        ∃ g ∈ R, ∃ δ : Gm L N, toK L N δ = g⁻¹ * γ := by sorry
