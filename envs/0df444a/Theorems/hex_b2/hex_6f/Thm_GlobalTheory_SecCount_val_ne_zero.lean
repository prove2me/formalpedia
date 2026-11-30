-- Prove2me | Theorems.hex_b2.hex_6f.Thm_GlobalTheory_SecCount_val_ne_zero
-- name    : GlobalTheory.SecCount.val_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:47:34.882529+00:00
-- url     : https://prove2.me/theorems/b26f08b2-d200-5bb3-8314-8383de07df17
-- title:
--   Sec Count: val ne zero
-- statement:
--   The Sec Count construction uses the val ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/CountQAtStGenericSectionPrimes.lean#L85-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/CountQAtStGenericSectionPrimes.lean#L85-L163

import Mathlib
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CountQAtStGenericSectionPrimes
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SecCount
open MvPolynomial

theorem GlobalTheory.SecCount.val_ne_zero {K Φ Ω L : Type} [Field K] [CommRing Φ] [Algebra K Φ] [Field Ω] [Algebra K Ω] [Field L]
    [Algebra K L] {D N : ℕ} (htr : Algebra.trdeg K Ω ≤ D) (g : Φ →ₐ[K] Ω) (S : ℕ → Φ → Prop) (val : ℕ → Φ → L)
    (hadd : ∀ k F G, S k F → S k G → S k (F + G) ∧ val k (F + G) = val k F + val k G)
    (hsmul : ∀ k (c : K) F, S k F → S k (c • F) ∧ val k (c • F) = algebraMap K L c * val k F)
    (hmul : ∀ k l F G, S k F → S l G → S (k + l) (F * G) ∧ val (k + l) (F * G) = val k F * val l G)
    (hker : ∀ k F, S k F → g F = 0 → val k F = 0)
    (w : Fin N → Φ) (hw : ∀ k, S 1 (w k)) (t : Fin (D + 1) × Fin N → L) (ht : AlgebraicIndependent K t)
    (h0 : ∑ k, t (0, k) * val 1 (w k) = 1) (hrel : ∀ i : Fin D, ∑ k, t (i.succ, k) * val 1 (w k) = 0)
    (k : ℕ) (F : Φ) (hF : S k F) (hg : g F ≠ 0) : val k F ≠ 0 := by sorry
