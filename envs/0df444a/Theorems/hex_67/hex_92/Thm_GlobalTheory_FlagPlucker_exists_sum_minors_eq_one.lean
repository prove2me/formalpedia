-- Prove2me | Theorems.hex_67.hex_92.Thm_GlobalTheory_FlagPlucker_exists_sum_minors_eq_one
-- name    : GlobalTheory.FlagPlucker.exists_sum_minors_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:07:06.673383+00:00
-- url     : https://prove2.me/theorems/67922ec2-daf3-5d87-b6d0-b15668e64bd8
-- title:
--   Flag Plucker: exists sum minors eq one
-- statement:
--   The Flag Plucker construction uses the exists sum minors eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsOfPulledBackLineBundlesOnFrames.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsOfPulledBackLineBundlesOnFrames.lean#L16-L25

import Mathlib
import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAmpleLBOfFiniteFibres
import Definitions.hex_26.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMulExpand
import Definitions.hex_a5.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsOfPulledBackLineBundlesOnFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.FlagMod GlobalTheory.FlagPlucker
open GlobalTheory GlobalTheory.FlagPlucker

theorem GlobalTheory.FlagPlucker.exists_sum_minors_eq_one {R : Type} [CommRing R] {n k d : ℕ} (hd : d ≤ k) (A : Matrix (Fin n) (Fin k) R)
    (B : Matrix (Fin k) (Fin n) R) (hBA : B * A = 1) :
    ∃ c : (Fin d → Fin n) → R, ∑ r, c r * (A.submatrix r (Fin.castLE hd)).det = 1 := by sorry
