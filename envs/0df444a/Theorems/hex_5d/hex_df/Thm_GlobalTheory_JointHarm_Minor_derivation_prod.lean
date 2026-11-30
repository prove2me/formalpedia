-- Prove2me | Theorems.hex_5d.hex_df.Thm_GlobalTheory_JointHarm_Minor_derivation_prod
-- name    : GlobalTheory.JointHarm.Minor.derivation_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:16:36.493353+00:00
-- url     : https://prove2.me/theorems/5ddfb17d-6c4c-5e41-86f3-43b1f192168e
-- title:
--   Minor: derivation prod
-- statement:
--   The Minor construction uses the derivation prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivationProdPow.lean#L10-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivationProdPow.lean#L10-L26

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_72.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivationProdPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.Minor

theorem GlobalTheory.JointHarm.Minor.derivation_prod {A ι : Type*} [CommRing A] [Algebra ℂ A] [DecidableEq ι]
    (D : Derivation ℂ A A) (s : Finset ι) (f : ι → A) :
    D (∏ i ∈ s, f i) = ∑ j ∈ s, ∏ i ∈ s, (if i = j then D (f i) else f i) := by sorry
