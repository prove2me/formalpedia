-- Prove2me | Theorems.hex_83.hex_d5.Thm_Formalism_L2_KerInert_RepLt_frameIntLt_of
-- name    : Formalism.L2.KerInert.RepLt.frameIntLt_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:52:08.093103+00:00
-- url     : https://prove2.me/theorems/83d5bbd5-718e-5565-81b0-b0a5b68e8850
-- title:
--   Rep Lt: frame Int Lt of
-- statement:
--   The Rep Lt construction uses the frame Int Lt of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/K1RepresentativesLTOfDictionary.lean#L36-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/K1RepresentativesLTOfDictionary.lean#L36-L64

import Definitions.hex_e3.hex_a1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepLt
import Definitions.hex_ee.hex_83.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrame
import Definitions.hex_10.hex_01.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepTwLat
import Definitions.hex_4a.hex_ae.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepAsm
import Definitions.hex_ca.hex_82.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepScal
import Definitions.hex_8b.hex_f6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepDataRec
import Definitions.hex_4c.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepTrace
import Definitions.hex_52.hex_76.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_K1RepresentativesLTOfDictionary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepLt
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.KerInert.RepFrame Formalism.L2.KerInert.RepTwLat
open Formalism.L2.G.Pend (Frm)
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
variable {p : ℕ} [Fact p.Prime] (X : Sys p) [IsFractionRing X.G.O X.G.Kf] (E : Formalism.L2.G.Pend.CEmbC X.G)
  (M : ∀ j, X.Lt j → ∀ v : X.Pl, Matrix (Fin ((X.Pj j).m + 1)) (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v))
  (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (D : D7)
  (large₂ : ∀ j, X.Lt j → X.Lt (j + 1) → Submodule (𝓞 D.host.E) (Fin ((X.Pj j).m + 1) → D.host.E))
  (Lg' : ∀ j, X.Lt j → X.Lt (j + 1) → Submodule (𝓞 D.host.E) (Fin ((X.Pj (j + 1)).m + 1) → D.host.E))

theorem Formalism.L2.KerInert.RepLt.frameIntLt_of (ρ : ∀ v : X.Pl, D.host.E →+* X.G.P.Qq v) (hM : MInv X M) (hT : TwInt X E)
    (hL : FrameLatMapLt X M hfin D large₂ Lg' ρ) : FrameIntLt X E hfin D large₂ Lg' M ρ := by sorry
