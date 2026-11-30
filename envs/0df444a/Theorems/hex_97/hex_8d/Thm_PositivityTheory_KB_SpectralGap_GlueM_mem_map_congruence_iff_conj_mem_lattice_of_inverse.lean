-- Prove2me | Theorems.hex_97.hex_8d.Thm_PositivityTheory_KB_SpectralGap_GlueM_mem_map_congruence_iff_conj_mem_lattice_of_inverse
-- name    : PositivityTheory.KB.SpectralGap.GlueM.mem_map_congruence_iff_conj_mem_lattice_of_inverse
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:13:24.410451+00:00
-- url     : https://prove2.me/theorems/978debc4-79f6-53f4-bdb9-91348e017bdc
-- title:
--   Glue M: mem map congruence iff conj mem lattice of inverse
-- statement:
--   The Glue M construction uses the mem map congruence iff conj mem lattice of inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PGlueM.lean#L75-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PGlueM.lean#L75-L115

import Definitions.hex_6c.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_Arith
import Definitions.hex_63.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGlueM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.GlueM
variable (L : Type) [Field L] [NumberField L] (N : ℕ)

theorem PositivityTheory.KB.SpectralGap.GlueM.mem_map_congruence_iff_conj_mem_lattice_of_inverse (π : 𝓞 L) (r : ℕ) (Di : Matrix (Fin N) (Fin N) L) (hDiD : Di * dg L N π r = 1)
    (hDDi : dg L N π r * Di = 1) (q : Sp L N) (s : InfinitePlace L → ℂˣ)
    (hq : ∀ w, (q w : Matrix (Fin N) (Fin N) ℂ) = (s w : ℂ) • (dg L N π r).map w.embedding) (y : Sp L N) :
    y ∈ (Kg L N π r).map (jS L N) ↔ q * y * q⁻¹ ∈ latS L N := by sorry
