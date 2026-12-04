-- Prove2me | Theorems.hex_7b.hex_5f.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_spherical_section_levi_mul
-- name    : PositivityTheory.Rg.Sw.HSt.HolTPf.spherical_section_levi_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:44.27299+00:00
-- url     : https://prove2.me/theorems/7b5f05f4-2e3b-566b-a287-55bcde5f6e93
-- title:
--   Hol TPf: spherical section levi mul
-- statement:
--   The Hol TPf construction uses the spherical section levi mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/SphericalSectionUnipotentInvariant.lean#L86-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/SphericalSectionUnipotentInvariant.lean#L86-L99

import Mathlib
import Definitions.hex_38.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolTBase
import Definitions.hex_b4.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_NormDetFirstBlockCompact
import Definitions.hex_a7.hex_db.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_SphericalSectionUnipotentInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.HSt.HolTPf.spherical_section_levi_mul (p q : ℕ) (e : ℤ) (a a' : Matrix (Fin n) (Fin n) ℂ) (x y : GR n) (hx : mR x = fromBlocks a 0 0 a') :
    F0 p q e (x * y) = F0 p q e x * F0 p q e y := by sorry
