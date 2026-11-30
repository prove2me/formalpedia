-- Prove2me | Theorems.hex_d4.hex_e4.Thm_PositivityTheory_KB_AffineStabilizerVanishing_aff_stab_top
-- name    : PositivityTheory.KB.AffineStabilizerVanishing.aff_stab_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:18:25.200274+00:00
-- url     : https://prove2.me/theorems/d4e4ca52-4c7d-528c-9b84-13c9c9c41aad
-- title:
--   Affine Stabilizer Vanishing: aff stab top
-- statement:
--   The Affine Stabilizer Vanishing construction uses the aff stab top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/Affine.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/Affine.lean#L46-L50

import Definitions.hex_1b.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PHeckeFormal
import Definitions.hex_c2.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_Affine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB

theorem PositivityTheory.KB.AffineStabilizerVanishing.aff_stab_top {R : Type} [CommRing R] (n r : ℕ) (g : GL (Fin n) R) (a b : Fin n) :
    (stab R n (n + r) (Nat.le_add_right n r) g : Matrix (Fin (n + r)) (Fin (n + r)) R) (Fin.castAdd r a)
      (Fin.castAdd r b) = (g : Matrix (Fin n) (Fin n) R) a b := by sorry
