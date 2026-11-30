-- Prove2me | Theorems.hex_aa.hex_68.Thm_LateralTheory_Q_SChainPf_bd_eq
-- name    : LateralTheory.Q.SChainPf.bd_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:44:30.581521+00:00
-- url     : https://prove2.me/theorems/aa68fe9b-019b-5305-9b3f-e0f085f99c57
-- title:
--   SChain Pf: bd eq
-- statement:
--   The SChain Pf construction uses the bd eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SChainPf.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SChainPf.lean#L19-L23

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_7e.hex_5f.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SChainPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.ZK
open LateralTheory LateralTheory.Q LateralTheory.Q.SChainPf
variable {A : Type} [CommRing A]

theorem LateralTheory.Q.SChainPf.bd_eq {G : Type} [Group G] (m : ℕ) :
    bd A G m = (groupHomology.inhomogeneousChains.d (Rep.trivial A G A) m).hom := by sorry
