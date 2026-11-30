-- Prove2me | Theorems.hex_5b.hex_ab.Thm_GlobalTheory_SecCount_frobenius_zero_not_mem_prime
-- name    : GlobalTheory.SecCount.frobenius_zero_not_mem_prime
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:58:12.223518+00:00
-- url     : https://prove2.me/theorems/5babd650-98d5-5de5-869c-9650ac16371a
-- title:
--   Sec Count: frobenius zero not mem prime
-- statement:
--   The Sec Count construction uses the frobenius zero not mem prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/CountQAtStGenericSectionPrimes.lean#L316-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/CountQAtStGenericSectionPrimes.lean#L316-L326

import Mathlib
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CountQAtStGenericSectionPrimes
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.SecCount.frobenius_zero_not_mem_prime (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j)
    (hG : GenFrEx (T.Q.Xo j) T.Q.c) (hT : GenFromTest (T.Q.Xo j) T.Q.c hG)
    (la : HeightOneSpectrum (𝓞 (recB h.toLawsCore).KO)) (N : ℕ) {wL : WeightFamilies.Wt D j}
    (w : Fin N → (recB h.toLawsCore).Cusp j wL) (Z : Comp (T.Q.Xo j) T.Q.c)
    (𝔮 : Ideal ↥(Frac0 (recPlus h j hj) la w)) (h𝔮 : 𝔮.IsPrime) (hJ : Jid (recPlus h j hj) la w ≤ 𝔮)
    (hK : RingHom.ker (phiZ (recPlus h j hj) la N (Om Z) (formsEvR j hG hT Z) w) ≤ 𝔮) (k : ℕ)
    (F : (recPlus h j hj).Forms)
    (hF : emb (recPlus h j hj) la N F ∈ Vw (recPlus h j hj) la N (addL (wt0 D j) wL k))
    (hg : formsEvR j hG hT Z F ≠ 0) : CurveLoc.fr0 (recPlus h j hj) la N w k F hF ∉ 𝔮 := by sorry
