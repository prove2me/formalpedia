-- Prove2me | Theorems.hex_d7.hex_27.Thm_P2M_GlobalTheory_NL_IoXQ_incl_io___127782110de0
-- name    : P2M_GlobalTheory_NL_IoXQ_incl_io___127782110de0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:13.96146+00:00
-- url     : https://prove2.me/theorems/d7270a8a-08cd-5d4e-9f76-0b65cbcfe2d0
-- title:
--   P2 M Global Theory NL Io XQ incl io   127782110de0: P2 M Global Theory NL Io XQ incl io   127782110de0
-- statement:
--   The P2 M Global Theory NL Io XQ incl io   127782110de0 construction uses the P2 M Global Theory NL Io XQ incl io   127782110de0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionXQFrobenius.lean#L153-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionXQFrobenius.lean#L153-L155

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

theorem P2M_GlobalTheory_NL_IoXQ_incl_io___127782110de0 (a : AA K LL) : inclR LL (E.io (W.φA a)) = φRW LL (inclR LL (E.io a)) := by sorry

alias «GlobalTheory».«NL».«IoXQ».«incl_io_φ» := P2M_GlobalTheory_NL_IoXQ_incl_io___127782110de0
