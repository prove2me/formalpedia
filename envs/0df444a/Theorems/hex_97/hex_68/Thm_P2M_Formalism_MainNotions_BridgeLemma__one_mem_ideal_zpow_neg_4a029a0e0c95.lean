-- Prove2me | Theorems.hex_97.hex_68.Thm_P2M_Formalism_MainNotions_BridgeLemma__one_mem_ideal_zpow_neg_4a029a0e0c95
-- name    : P2M_Formalism_MainNotions_BridgeLemma__one_mem_ideal_zpow_neg_4a029a0e0c95
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:59:59.720136+00:00
-- url     : https://prove2.me/theorems/9768c7f5-072c-52f9-a20a-1ca66f8a5c5a
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  one mem ideal zpow neg 4a029a0e0c95: P2 M Formalism Main Notions Bridge Lemma  one mem ideal zpow neg 4a029a0e0c95
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  one mem ideal zpow neg 4a029a0e0c95 construction uses the P2 M Formalism Main Notions Bridge Lemma  one mem ideal zpow neg 4a029a0e0c95 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/DifferentIdealMapNeBot.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/DifferentIdealMapNeBot.lean#L12-L20

import Definitions.hex_36.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericDetOfFlagProductBound
import Definitions.hex_bf.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DifferentIdealMapNeBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
open scoped nonZeroDivisors

theorem P2M_Formalism_MainNotions_BridgeLemma__one_mem_ideal_zpow_neg_4a029a0e0c95 {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (I : Ideal R) (hI : I ≠ ⊥) (n : ℕ) : (1 : K) ∈ ((I : FractionalIdeal R⁰ K) ^ (-(n : ℤ))) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«one_mem_ideal_zpow_neg» := P2M_Formalism_MainNotions_BridgeLemma__one_mem_ideal_zpow_neg_4a029a0e0c95
