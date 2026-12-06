-- Prove2me | Theorems.hex_73.hex_6c.Thm_GlobalTheory_CompanionTheory_GE_KerSeq_kerSC_shortExact
-- name    : GlobalTheory.CompanionTheory.GE.KerSeq.kerSC_shortExact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T21:01:11.924973+00:00
-- url     : https://prove2.me/theorems/736c2338-fbb4-5e90-b01e-79c5bc25b340
-- title:
--   Ker Seq: ker SC short Exact
-- statement:
--   The Ker Seq construction uses the ker SC short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KerSCShortExact.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KerSCShortExact.lean#L63-L67

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_4d.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KerSCShortExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.KerSeq
variable {X : Scheme.{0}} {k : ℕ} {M : ℕ → X.Modules}

theorem GlobalTheory.CompanionTheory.GE.KerSeq.kerSC_shortExact (T : Fin k → ∀ e, M e ⟶ M (e + 1)) (d e : ℕ) [Epi (sumMap T d e)] :
    (kerSC T d e).ShortExact := by sorry
