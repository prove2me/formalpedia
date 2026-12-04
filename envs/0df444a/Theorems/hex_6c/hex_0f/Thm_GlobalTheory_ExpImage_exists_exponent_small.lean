-- Prove2me | Theorems.hex_6c.hex_0f.Thm_GlobalTheory_ExpImage_exists_exponent_small
-- name    : GlobalTheory.ExpImage.exists_exponent_small
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:43:26.024397+00:00
-- url     : https://prove2.me/theorems/6c0f8f89-f40c-510c-9a5c-6b3a98081ec4
-- title:
--   Exp Image: exists exponent small
-- statement:
--   The Exp Image construction uses the exists exponent small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowMulInvPowMemAinfFilLattice.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowMulInvPowMemAinfFilLattice.lean#L14-L26

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_f1.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfInvPiModXiPowBoundedDenominatorStatement
import Definitions.hex_46.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowMulInvPowMemAinfFilLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.ExpImage
open GlobalTheory GlobalTheory.ExpImage

theorem GlobalTheory.ExpImage.exists_exponent_small {l s : ℕ} (hl : l.Prime) (hs : Lev l s) (M n k : ℕ) (hM : 1 ≤ M)
    (hk : 2 * (M + n) ≤ k) : ∃ N : ℕ, k + 1 ≤ (l - 1) * N ∧ N + M - 1 + n ≤ s * k := by sorry
