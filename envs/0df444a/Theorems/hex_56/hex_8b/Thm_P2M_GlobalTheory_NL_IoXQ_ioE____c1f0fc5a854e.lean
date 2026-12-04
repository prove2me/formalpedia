-- Prove2me | Theorems.hex_56.hex_8b.Thm_P2M_GlobalTheory_NL_IoXQ_ioE____c1f0fc5a854e
-- name    : P2M_GlobalTheory_NL_IoXQ_ioE____c1f0fc5a854e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:34:59.669185+00:00
-- url     : https://prove2.me/theorems/568b0074-a5bb-511d-83ce-834afdecabff
-- title:
--   P2 M Global Theory NL Io XQ io E    c1f0fc5a854e: P2 M Global Theory NL Io XQ io E    c1f0fc5a854e
-- statement:
--   The P2 M Global Theory NL Io XQ io E    c1f0fc5a854e construction uses the P2 M Global Theory NL Io XQ io E    c1f0fc5a854e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionXQFrobenius.lean#L150-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionXQFrobenius.lean#L150-L151

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInter
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.IoXQ
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL PowerSeries
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {K : FinExt l} {LL : FinExt l}
  {W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K))} {s : ℕ}
  (E : EtTie W (RA LL) (RW LL) (inclR LL) (φRW LL) (fun g : ↥(GK K) => AI.gRW LL (g : GQ l))
    ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] (WittVector.teichmuller l (AI.εroot s) - 1)))

theorem P2M_GlobalTheory_NL_IoXQ_ioE____c1f0fc5a854e (x : W.EE) : E.ioE (W.φE x) = φRW LL (E.ioE x) := by sorry

alias «GlobalTheory».«NL».«IoXQ».«ioE_φ'» := P2M_GlobalTheory_NL_IoXQ_ioE____c1f0fc5a854e
