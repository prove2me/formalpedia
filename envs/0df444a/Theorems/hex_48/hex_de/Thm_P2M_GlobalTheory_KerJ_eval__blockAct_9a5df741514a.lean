-- Prove2me | Theorems.hex_48.hex_de.Thm_P2M_GlobalTheory_KerJ_eval__blockAct_9a5df741514a
-- name    : P2M_GlobalTheory_KerJ_eval__blockAct_9a5df741514a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T14:03:09.409573+00:00
-- url     : https://prove2.me/theorems/48dec1c1-5659-5264-8cc9-82b94a9a988e
-- title:
--   P2 M Global Theory Ker J eval  block Act 9a5df741514a: P2 M Global Theory Ker J eval  block Act 9a5df741514a
-- statement:
--   The P2 M Global Theory Ker J eval  block Act 9a5df741514a construction uses the P2 M Global Theory Ker J eval  block Act 9a5df741514a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EvGLawOfFixedCol.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EvGLawOfFixedCol.lean#L14-L23

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_ce.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FormsPin
import Definitions.hex_2f.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EvGLawOfFixedCol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker MvPolynomial
open GlobalTheory GlobalTheory.KerJ

theorem P2M_GlobalTheory_KerJ_eval__blockAct_9a5df741514a {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ} (σ : K →+* ℂ)
    (g : ι → Matrix (Fin n) (Fin n) K) (x : ι × Fin n × Fin n → ℂ) (P : Pol K ι n) :
    eval₂ σ x (Formalism.GradedWeylDivisibility.blockAct K g P) =
      eval₂ σ (fun k => ((g k.1).map σ * Matrix.of (fun a t => x (k.1, a, t))) k.2.1 k.2.2) P := by sorry

alias «GlobalTheory».«KerJ».«eval₂_blockAct» := P2M_GlobalTheory_KerJ_eval__blockAct_9a5df741514a
