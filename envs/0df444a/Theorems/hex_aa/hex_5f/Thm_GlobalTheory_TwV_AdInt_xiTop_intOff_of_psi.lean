-- Prove2me | Theorems.hex_aa.hex_5f.Thm_GlobalTheory_TwV_AdInt_xiTop_intOff_of_psi
-- name    : GlobalTheory.TwV.AdInt.xiTop_intOff_of_psi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T17:10:14.501819+00:00
-- url     : https://prove2.me/theorems/aa5f2139-6c25-5298-911e-09ef19d729af
-- title:
--   Ad Int: xi Top int Off of psi
-- statement:
--   The Ad Int construction uses the xi Top int Off of psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicFiniteDatumIntegralOffBadPrimes.lean#L61-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicFiniteDatumIntegralOffBadPrimes.lean#L61-L76

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_9c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntegralOffPrimesMatrixStepEntryData
import Definitions.hex_e5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrecedingStepDatumIntegralAwayFromLevels
import Definitions.hex_fe.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepKernelDataIntegralAwayFromLevels
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemOfPrimeDvdAbsNorm
import Definitions.hex_79.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainLocalDataIntegralOffLevels
import Definitions.hex_63.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicFiniteDatumIntegralOffBadPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.AdInt
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {Kc : G.Consts} {Y : DivX D} {cX : ExtraC}
  {ex : Extra D L hT Gi Gl Kc Y cX}

theorem GlobalTheory.TwV.AdInt.xiTop_intOff_of_psi (t : KerEntTied ex) (u : D.what₂.Word) (μ : D.what₂.Tup)
    (hpsi : ∀ P x, IsIntegral ℤ ((t.cst μ).psi P x)) (i : ℕ) (p : ChPt (R := D.R) t.sel (t.tup μ) (t.word u) i)
    (Yb : Set (Sp t.X.E (D.R.N i))) (p' : ChPt (R := D.R) t.sel (t.tup μ) (t.word u) (i + 1))
    (x : HomE t.X.E (D.R.N i) (D.R.N (i + 1))) :
    IntOff (t.O u μ).S (t.seam.σ₀ (XiTop t.Ch t.sel (t.tup μ) (t.cst μ) i p Yb p' x)) := by sorry
