-- Prove2me | Theorems.hex_51.hex_eb.Thm_LateralTheory_Q_SChainPf_S_pair
-- name    : LateralTheory.Q.SChainPf.S_pair
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:44:27.867364+00:00
-- url     : https://prove2.me/theorems/51ebcf08-b39a-54ce-9ea2-4501f509b380
-- title:
--   SChain Pf: S pair
-- statement:
--   The SChain Pf construction uses the S pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SChainPf.lean#L90-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SChainPf.lean#L90-L97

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

theorem LateralTheory.Q.SChainPf.S_pair (n : ℕ) : (S n : A) + S (n + 1) = -1 := by sorry
