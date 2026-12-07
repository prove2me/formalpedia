-- Prove2me | Theorems.hex_7d.hex_3b.Thm_GlobalTheory_CompanionTheory_BZRes_finite_image_of_rightInvariant
-- name    : GlobalTheory.CompanionTheory.BZRes.finite_image_of_rightInvariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:50:32.59792+00:00
-- url     : https://prove2.me/theorems/7d3bc633-6c63-5c62-a528-2d75dd280a30
-- title:
--   BZRes: finite image of right Invariant
-- statement:
--   The BZRes construction uses the finite image of right Invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionConstructedFromDoubleCoset.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionConstructedFromDoubleCoset.lean#L13-L25

import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_03.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideTail
import Definitions.hex_cf.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionConstructedFromDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZRes Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZRes

theorem GlobalTheory.CompanionTheory.BZRes.finite_image_of_rightInvariant {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] {W : Type}
    (φ : P → W) (K' : Subgroup P) (hK' : IsOpen (K' : Set P)) (hinv : ∀ (p : P), ∀ κ ∈ K', φ (p * κ) = φ p)
    {C : Set P} (hC : IsCompact C) : (φ '' C).Finite := by sorry
