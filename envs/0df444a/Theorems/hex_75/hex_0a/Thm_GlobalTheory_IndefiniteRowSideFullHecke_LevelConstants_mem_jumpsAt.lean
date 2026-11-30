-- Prove2me | Theorems.hex_75.hex_0a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelConstants_mem_jumpsAt
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.LevelConstants.mem_jumpsAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:08:42.661213+00:00
-- url     : https://prove2.me/theorems/750a5e5c-a65a-5a3c-b3d6-51a4107f8e1b
-- title:
--   Level Constants: mem jumps At
-- statement:
--   The Level Constants construction uses the mem jumps At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/WeakIdealLattices.lean#L159-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/WeakIdealLattices.lean#L159-L165

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_d0.hex_e7.Def_Formalism_WeaklyAdmissibleFiltrations_StatementTor
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_cf.hex_74.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_WeakIdealLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LevelConstants
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
variable {l : ℕ} [Fact l.Prime]
variable {K LL : FinExt l}
variable {P : LocPrime l} (AI : LocAinf l P)

theorem GlobalTheory.IndefiniteRowSideFullHecke.LevelConstants.mem_jumpsAt {s : ℕ} {hK : K.1 ≤ Ks K s} {M₀ h₀ : ℕ} {T : Lat K LL}
    (hW : HypW AI s hK M₀ h₀ T) (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (u : ℤ) :
    u ∈ jumpsAt P T τ M₀ h₀ ↔ IsJumpV (P.PD K) T.ρ τ u := by sorry
