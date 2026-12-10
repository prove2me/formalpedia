-- Prove2me | Theorems.hex_d7.hex_50.Thm_Formalism_L2_Col_clXQ_src_of_cov
-- name    : Formalism.L2.Col.clXQ_src_of_cov
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T20:41:59.28682+00:00
-- url     : https://prove2.me/theorems/d7501fcc-02cc-5581-a31f-db2ca1f2cfe0
-- title:
--   Col: cl XQ src of cov
-- statement:
--   The Col construction uses the cl XQ src of cov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/UnfoldingPhiCompLeftUnipotentSource.lean#L227-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/UnfoldingPhiCompLeftUnipotentSource.lean#L227-L260

import Definitions.hex_41.hex_d3.Def_Formalism_LocalToGlobal_Columns_ChainLawXiQ
import Definitions.hex_59.hex_8e.Def_Formalism_LocalToGlobal_Columns_XiFirstLawAllLevels
import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Definitions.hex_7b.hex_67.Def_Formalism_LocalToGlobal_Columns_UnfoldingPhiCompLeftUnipotentSource
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (cst : LocCst X (rowSG Pr sel mu))
variable {Ch sel mu cst}

theorem Formalism.L2.Col.clXQ_src_of_cov {i : ℕ} {w : rowSG Pr sel mu} (hw : w.1 ∉ Pr.vGs) (hu : ((qOf w.1 : ℕ) : 𝓞 X.E) ∉ w.1.asIdeal ^ 2)
    (hi : i + 2 ≤ R.m) {hal : AutY X R i} {hbe : AutY X R (i + 1)}
    (hψ : ∀ r ∈ Loc.Cbe (Jat (Pr := Pr) cst.sharp i w.1) hal, cst.psi w (Loc.n1Arg r) ≠ 0)
    (hcov : XiCovSrcQ Ch sel mu cst i w hal hbe) : SourceEquivarianceAtPrime Ch sel mu cst i w hal hbe := by sorry
