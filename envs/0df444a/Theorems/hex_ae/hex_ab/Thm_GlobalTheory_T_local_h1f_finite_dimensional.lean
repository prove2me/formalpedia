-- Prove2me | Theorems.hex_ae.hex_ab.Thm_GlobalTheory_T_local_h1f_finite_dimensional
-- name    : GlobalTheory.T.local_h1f_finite_dimensional
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:42:37.306144+00:00
-- url     : https://prove2.me/theorems/aeab4a3c-3a0e-5f11-8ea4-fa1977b1fb45
-- title:
--   T: local h1f finite dimensional
-- statement:
--   The T construction uses the local h1f finite dimensional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalH1fFiniteDimensionalStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalH1fFiniteDimensionalStatement.lean#L9-L10

import Mathlib
import Definitions.hex_50.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalH1fFiniteDimensional
import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_24.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalH1fFiniteDimensionalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_h1f_finite_dimensional : Formalism.GaloisCohomology.LocalFinitenessK → ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K LL : FinExt l) (k : ℕ) (M : ↥(GK K) →* Matrix (Fin k) (Fin k) ↥LL.1), Continuous (fun g => M g) → (∀ g a b, ‖((M g a b : ↥LL.1) : Om l)‖ ≤ 1) → Module.Finite ↥LL.1 (FiniteCohomology (P.PD K) (matRep M)) := by sorry
