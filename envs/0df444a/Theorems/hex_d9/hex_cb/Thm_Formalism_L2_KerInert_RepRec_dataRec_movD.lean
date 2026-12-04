-- Prove2me | Theorems.hex_d9.hex_cb.Thm_Formalism_L2_KerInert_RepRec_dataRec_movD
-- name    : Formalism.L2.KerInert.RepRec.dataRec_movD
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:55:21.684481+00:00
-- url     : https://prove2.me/theorems/d9cbd80f-92ff-5ba5-afcd-89102d41cc36
-- title:
--   Rep Rec: data Rec mov D
-- statement:
--   The Rep Rec construction uses the data Rec mov D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepDataRec.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepDataRec.lean#L31-L35

import Definitions.hex_e7.hex_99.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepRec
import Definitions.hex_b1.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepComb
import Definitions.hex_8b.hex_f6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepDataRec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepRec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker

theorem Formalism.L2.KerInert.RepRec.dataRec_movD {p : ℕ} [Fact p.Prime] (X : Formalism.MainNotions.FormalGroupSystem.Sys p) (D : D7) (cl : ℕ)
    (Ξ : ∀ j, X.Lt j → X.Lt (j + 1) → Formalism.L2.Col.HomE D.host.E ((X.Pj j).m + 1) ((X.Pj (j + 1)).m + 1) → ℂ) (G : ∀ j, X.Lt j → X.Lt (j + 1) → (Formalism.L2.Col.Sp D.host.E ((X.Pj j).m + 1) ≃ₗ[D.host.E] Formalism.L2.Col.Sp D.host.E ((X.Pj j).m + 1))) (G' : ∀ j, X.Lt j → X.Lt (j + 1) → (Formalism.L2.Col.Sp D.host.E ((X.Pj (j + 1)).m + 1) ≃ₗ[D.host.E] Formalism.L2.Col.Sp D.host.E ((X.Pj (j + 1)).m + 1))) (h : DataRec X D cl Ξ) :
    DataRec X D cl (fun j La La' => Formalism.L2.PairingIndexBounds.F.movD (Ξ j La La') (G j La La') (G' j La La')) := by sorry
