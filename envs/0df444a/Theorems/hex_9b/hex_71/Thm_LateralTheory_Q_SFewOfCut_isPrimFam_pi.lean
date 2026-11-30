-- Prove2me | Theorems.hex_9b.hex_71.Thm_LateralTheory_Q_SFewOfCut_isPrimFam_pi
-- name    : LateralTheory.Q.SFewOfCut.isPrimFam_pi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:41:55.262276+00:00
-- url     : https://prove2.me/theorems/9b71676e-7cf0-519a-8fd5-495f4968f4bc
-- title:
--   SFew Of Cut: is Prim Fam pi
-- statement:
--   The SFew Of Cut construction uses the is Prim Fam pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SFewOfCut.lean#L147-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SFewOfCut.lean#L147-L151

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_bc.hex_75.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SFewOfCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace IsDedekindDomain UpperTheory.V.KL UpperTheory.V.ZK
open LateralTheory LateralTheory.Q LateralTheory.Q.SFewOfCut

theorem LateralTheory.Q.SFewOfCut.isPrimFam_pi {R A I : Type} [CommRing R] [CommRing A] {m : ℕ}
    (Φ : I → ∀ n : ℕ, Ch A (GL (Fin n) R) (m + 1) →ₗ[A] A) (h : ∀ i, IsPrimFam (Φ i)) :
    IsPrimFam fun n => LinearMap.pi fun i => Φ i n := by sorry
