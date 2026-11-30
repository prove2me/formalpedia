-- Prove2me | Theorems.hex_62.hex_d7.Thm_GlobalTheory_SecCount_frobenius_zero_not_mem_of_trdeg
-- name    : GlobalTheory.SecCount.frobenius_zero_not_mem_of_trdeg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:47:50.819575+00:00
-- url     : https://prove2.me/theorems/62d70b15-90cb-583f-99d7-0047583ff843
-- title:
--   Sec Count: frobenius zero not mem of trdeg
-- statement:
--   The Sec Count construction uses the frobenius zero not mem of trdeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/CountQAtStGenericSectionPrimes.lean#L217-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/CountQAtStGenericSectionPrimes.lean#L217-L293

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
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  (N : ℕ)
variable {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
set_option maxHeartbeats 1000000

theorem GlobalTheory.SecCount.frobenius_zero_not_mem_of_trdeg {Ω : Type} [Field Ω] [Algebra B.KO Ω] (gF : X.Forms →ₐ[B.KO] Ω)
    (htr : Algebra.trdeg B.KO Ω ≤ WeightFamilies.dimY D j) (𝔮 : Ideal ↥(Frac0 X la w)) (h𝔮 : 𝔮.IsPrime) (hJ : Jid X la w ≤ 𝔮)
    (hK : RingHom.ker (phiZ X la N Ω gF w) ≤ 𝔮) (k : ℕ) (F : X.Forms)
    (hF : emb X la N F ∈ Vw X la N (addL (wt0 D j) wL k)) (hg : gF F ≠ 0) : CurveLoc.fr0 X la N w k F hF ∉ 𝔮 := by sorry
