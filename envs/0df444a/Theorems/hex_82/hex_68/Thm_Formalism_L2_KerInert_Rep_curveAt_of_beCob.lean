-- Prove2me | Theorems.hex_82.hex_68.Thm_Formalism_L2_KerInert_Rep_curveAt_of_beCob
-- name    : Formalism.L2.KerInert.Rep.curveAt_of_beCob
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:54:28.701139+00:00
-- url     : https://prove2.me/theorems/82689d1d-52f9-536e-84f1-6352d4831c53
-- title:
--   Rep: curve At of be Cob
-- statement:
--   The Rep construction uses the curve At of be Cob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepAsm.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepAsm.lean#L46-L52

import Definitions.hex_6b.hex_f2.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRep
import Definitions.hex_b9.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConstantCoeffFormalSum
import Definitions.hex_99.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepDict
import Definitions.hex_ad.hex_11.Def_Formalism_LocalToGlobal_InertKernelTheory_SclY
import Definitions.hex_4a.hex_ae.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Rep
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.Th1.D Formalism.L2.Th1.Top Formalism.L2.KerInert.K1
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (cob UnrOK IsLawOfLog)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.G.Pend (k0ToC wittFractionAlgebraCp OcC Frm thA thFOf)
open Formalism.MainNotions.FormalGroupSystem (Sys)

theorem Formalism.L2.KerInert.Rep.curveAt_of_beCob (H : Formalism.L2.KerInert.BeCob.BeCobTie) (D : Formalism.BasicNotions.D7)
    (cc : Ideal (NumberField.RingOfIntegers D.host.K)) (δ : ℂ) {l : ℕ} [Fact l.Prime] {g : Formalism.MainNotions.GL3Theta.G1 l}
    (hLT : Formalism.L2.G.Pend.LTIso g) (hA : Formalism.MainNotions.GL3Theta.At D cc δ g) (h5 : 5 ≤ l) (hI : Formalism.MainNotions.GL3Theta.InertK D l)
    (hM : Formalism.MainNotions.GL3Theta.ModelOverW g.lam g.abelian₂ g.C) :
    ∃ g2 g3 ε s2 : MaximalUnramifiedExtension l, CurveAt l (Formalism.L2.G.Pend.beLT hLT) g2 g3 ε s2 := by sorry
