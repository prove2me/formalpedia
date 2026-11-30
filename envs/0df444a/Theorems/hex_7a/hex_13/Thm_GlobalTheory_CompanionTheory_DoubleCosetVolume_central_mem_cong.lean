-- Prove2me | Theorems.hex_7a.hex_13.Thm_GlobalTheory_CompanionTheory_DoubleCosetVolume_central_mem_cong
-- name    : GlobalTheory.CompanionTheory.DoubleCosetVolume.central_mem_cong
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:19:24.668048+00:00
-- url     : https://prove2.me/theorems/7a13dbdc-1efa-50f1-96f5-3a825716f026
-- title:
--   Double Coset Volume: central mem cong
-- statement:
--   The Double Coset Volume construction uses the central mem cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasureImageDoubleCoset.lean#L111-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasureImageDoubleCoset.lean#L111-L152

import Mathlib
import Definitions.hex_4e.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsTemperedCoeff
import Definitions.hex_85.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrincipalCongruence
import Definitions.hex_02.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenIsCompactPrincipal
import Definitions.hex_00.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValZpowIff
import Definitions.hex_b4.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasureImageDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.LocGL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DoubleCosetVolume
open ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k]

theorem GlobalTheory.CompanionTheory.DoubleCosetVolume.central_mem_cong {N : ℕ} {r : ValueGroupWithZero k} (hr : r < 1)
    (t : GL (Fin N) k) (d : Fin N → k) (hd : ∀ i, d i ≠ 0)
    (ht : (t : Matrix (Fin N) (Fin N) k) = Matrix.diagonal d)
    (g h z : GL (Fin N) k)
    (hg : ∀ i j, valuation k ((g : Matrix (Fin N) (Fin N) k) i j - (1 : Matrix (Fin N) (Fin N) k) i j) ≤ r)
    (hh : ∀ i j, valuation k ((h : Matrix (Fin N) (Fin N) k) i j - (1 : Matrix (Fin N) (Fin N) k) i j) ≤ r)
    (hz : z ∈ Subgroup.center (GL (Fin N) k)) (hgz : g = t * h * t⁻¹ * z) :
    ∀ i j, valuation k ((z : Matrix (Fin N) (Fin N) k) i j - (1 : Matrix (Fin N) (Fin N) k) i j) ≤ r := by sorry
